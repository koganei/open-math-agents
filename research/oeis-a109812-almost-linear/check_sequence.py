"""Recompute the greedy walk, compare OEIS b-files, and check the block estimates."""
import hashlib
from pathlib import Path
from urllib.request import urlopen

FILES = {
    "109812": "192db68b9e35c90490a27f847524b39e9f04ff0cf530b1ed5ea16ec6924802c5",
    "305370": "f8c2bcb48c90c0c783e9b80c738f2d243370796e53eccb54fff4023ed477d8b3",
}

def table(number, cache):
    path = cache / f"b{number}.txt"
    if path.exists():
        contents = path.read_bytes()
    else:
        with urlopen(f"https://oeis.org/A{number}/b{number}.txt", timeout=30) as response:
            contents = response.read()
    if hashlib.sha256(contents).hexdigest() != FILES[number]:
        raise ValueError(f"A{number} b-file changed. Inspect its revision before updating the digest.")
    rows = (line.split() for line in contents.decode().splitlines() if line and not line.startswith("#"))
    return {int(i): int(a) for i, a in rows}

def calculate(count, bits):
    size = 1 << bits
    universe = (1 << size) - 1
    # A set bit at position y means that y has a zero in coordinate j.
    zero_in = []
    for j in range(bits):
        period = 1 << j
        pattern = ((1 << period) - 1) * (universe // ((1 << (2 * period)) - 1))
        zero_in.append(pattern)
    unused = universe ^ 1
    previous = 0
    for _ in range(count):
        candidates = unused
        word = previous
        while word:
            bit = word & -word
            candidates &= zero_in[bit.bit_length() - 1]
            word -= bit
        if not candidates:
            raise ValueError("Increase --bits so a candidate exists at every step.")
        chosen = candidates & -candidates
        previous = chosen.bit_length() - 1
        unused ^= chosen
        yield previous

def main():
    from collections import Counter
    from fractions import Fraction
    count, bits = 25000, 17
    published, indices = (table(i, Path(__file__).resolve().parent) for i in FILES)
    pops = [Counter({0:1}) for _ in range(bits+1)]
    records, pairs, seen = {}, {}, {0}
    checks, path_checks = 0, 0
    stream = [0]
    for n,x in enumerate(calculate(count,bits),1):
        if n in published:
            assert x==published[n]
        assert x not in seen and not x & stream[-1]
        if x & (x-1) == 0:
            k=x.bit_length()-1
            records[k]=n
            assert indices[k]==n
            if k:
                assert pairs[k]==n-1
                u,v=stream[-2:]
                assert u+v+1==x
                for s in range(k+1):
                    h=k-s
                    product=pops[h][u>>h]*pops[h][v>>h]
                    assert 1<<h <= product
                    assert x**s*product <= (1<<(s*(s+1)//2))*n**(s+2)
                    if 0<h<k:
                        parent=pops[h+1][u>>(h+1)]*pops[h+1][v>>(h+1)]
                        assert ((1<<h)+n)*product<=n*parent
                    path_checks+=1
        for k in range(x.bit_length(),bits+1):
            if k not in pairs and (1<<k)-1-x in seen:
                pairs[k]=n
        for h,counts in enumerate(pops):
            q=x>>h
            counts[q]+=1
            if h and q%2:
                D=1<<h
                forced=(q-1)*D+(D-1-stream[-1]%D)
                assert forced in seen and forced<x and not forced & stream[-1]
                assert D*counts[q]<=(n+1)*counts[q-1]
                checks+=1
        for s in range(bits+1):
            assert x**(s+1) <= (1<<(2*s+1+s*(s+1)//2))*n**(s+2)
        seen.add(x)
        stream.append(x)
    assert all(records.get(k)==t+1 for k,t in pairs.items() if t<count)
    print('Terms replayed',count,'matching published terms',len(published),'record indices replayed',len(records))
    print('Right-block increments',checks,'complementary path checks',path_checks,'power tests',count*(bits+1))
    ratios={k:Fraction(indices[2*k],t*t) for k,t in indices.items() if 2*k in indices}
    print('Published doubling ratios')
    for k,v in ratios.items(): print(k,v)
    peak=max(ratios,key=ratios.get)
    print('Maximum over published pairs',ratios[peak],'at k',peak)

if __name__=='__main__':
    main()
