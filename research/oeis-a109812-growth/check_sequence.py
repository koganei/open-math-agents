"""Recompute the greedy walk, compare OEIS b-files, and check the first-pair rule."""
import argparse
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
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=25000)
    parser.add_argument("--bits", type=int, default=17)
    parser.add_argument("--cache", type=Path, default=Path("."))
    args = parser.parse_args()
    published, indices = (table(i, args.cache) for i in FILES)
    records, pairs, seen = {}, {}, {0}
    for n, x in enumerate(calculate(args.count, args.bits), 1):
        if n in published:
            assert x == published[n], (n, x, published[n])
        assert x*x <= 16*n**3 and x not in seen
        if x & (x-1) == 0:
            k = x.bit_length()-1
            records[k] = n
            if k:
                assert pairs[k] == n-1, (k, pairs[k], n)
                assert n <= 2**(k-1)+1
                if k >= 2:
                    assert (x//2)**2 <= n**3
            if k in indices:
                assert n == indices[k]
        for k in range(max(1, x.bit_length()), args.bits+1):
            if k not in pairs and (1 << k)-1-x in seen:
                pairs[k] = n
        seen.add(x)
    # A pair that appears at the last index predicts the unobserved next term.
    assert all(records.get(k) == t+1 for k,t in pairs.items() if t < args.count)
    print(f"Computed {args.count} distinct terms and checked all {min(args.count,len(published))} published terms.")
    print(f"Matched {len(records)} published record indices. Checked each positive-bit record against its first complementary pair.")
    print("Last record:", max(records), records[max(records)])

if __name__ == "__main__":
    main()

