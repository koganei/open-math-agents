"""Exact fixed-area Ferrers minimization. Standard library only."""
import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement, groupby
from math import comb, prod


def row_lengths(h):
    """Weakly decreasing row lengths from column multiplicities h[0],...,h[k]."""
    total = 0
    answer = []
    for count in reversed(h[1:]):
        total += count
        answer.append(total)
    return tuple(reversed(answer))


def block_count(h):
    """Count dominated diagrams by processing maximal blocks of equal-height columns."""
    k = len(h) - 1
    prev = [0] * k + [1]
    for cap in range(k, -1, -1):
        length = h[cap]
        if not length:
            continue
        # Given previous height s, a decreasing block ending at t has
        # length-1 other entries in [t, min(s, cap)], with repetition.
        ways = [comb(length - 1 + d, d) for d in range(cap + 1)]
        nxt = [0] * (k + 1)
        for s, count in enumerate(prev):
            if count:
                top = min(s, cap)
                for t in range(top + 1):
                    nxt[t] += count * ways[top-t]
        prev = nxt
    return sum(prev)


def no_exchange(counts):
    occupied = sorted(counts)
    return all(counts[x] < z-y or counts[y] < z-x or counts[z] < y-x
               for x,y,z in combinations(occupied, 3))


def candidates(k, a, area):
    """All possible minimizing histograms after the proved pruning tests."""
    if k == 0:
        yield (a,)
        return
    indices = range(k + 1)
    # The two largest multiplicities determine the rest of a moment solve.
    # Break ties by height to visit each histogram exactly once.
    for i, j in combinations(indices, 2):
        small = tuple(t for t in indices if t != i and t != j)
        h = [0] * (k + 1)
        def extend(at, count, mass, multiplicity_product):
            if at < len(small):
                t = small[at]
                for v in range(min(k - 1, count) + 1):
                    if t*v > mass or multiplicity_product*(v+1) > (a+1)*(area+1):
                        break
                    if k*(count-v) < mass-t*v:
                        continue
                    h[t] = v
                    yield from extend(at+1, count-v, mass-t*v, multiplicity_product*(v+1))
                return
            v, rem = divmod(mass-i*count, j-i)
            if rem or not 0 <= v <= count:
                return
            h[i], h[j] = count-v, v
            if {i,j} != set(sorted(indices, key=lambda t: (-h[t],t))[:2]):
                return
            if multiplicity_product * (h[i]+1)*(h[j]+1) > (a+1)*(area+1):
                return
            if not no_exchange({t:h[t] for t in indices if h[t]}):
                return
            # A single minimizer satisfies the exchange tests in both orientations.
            transposed = Counter(row_lengths(h))
            if prod(v+1 for v in transposed.values()) > (k+1)*(area+1):
                return
            if not no_exchange(transposed):
                return
            yield tuple(h)
        yield from extend(0, a, area, 1)


def solve(k, a, area):
    if min(k,a,area)<0 or area>k*a:
        raise ValueError("prescribed area must fit inside the rectangle")
    transpose = k > a
    d, long_side = (a,k) if transpose else (k,a)
    best = witness = None
    tested = 0
    for h in candidates(d, long_side, area):
        val = block_count(h)
        tested += 1
        if best is None or val < best:
            best, witness = val, h
    assert witness is not None
    if transpose:
        runs = [(j,witness[j]) for j in range(d, -1, -1) if witness[j]]
    else:
        runs = [(v,sum(1 for _ in group)) for v,group in groupby(row_lengths(witness))]
    assert sum(n for _,n in runs)==k and sum(v*n for v,n in runs)==area
    return best, runs, tested


def narayana(h):
    """Independent evaluation of the source's lower-Hessenberg binomial determinant."""
    b = row_lengths(h)[::-1]
    values = [1]
    for m in range(1,len(b)+1):
        values.append(sum((-1)**(j-1)*comb(b[m-j]+1,j)*values[m-j] for j in range(1,m+1)))
    return values[-1]


def profile(rows, a):
    return tuple(sum(sum(b>c for b in rows)==i for c in range(a)) for i in range(len(rows)+1))


def checks():
    intervals = shapes = 0
    for k in range(9):
        for a in range(k,11):
            best = [None]*(k*a+1)
            all_rows = list(combinations_with_replacement(range(a+1),k))
            for asc in all_rows:
                area = sum(asc)
                h = profile(asc[::-1],a)
                v = block_count(h)
                assert v==narayana(h)
                if k<=4 and a<=6:
                    assert v==sum(all(x<=y for x,y in zip(other,asc)) for other in all_rows)
                if best[area] is None or v<best[area]:
                    best[area]=v
                shapes += 1
            for area,opt in enumerate(best):
                assert solve(k,a,area)[0]==opt and solve(a,k,area)[0]==opt
                intervals += 1
    print(f"{shapes} diagram counts and {intervals} fixed-area minima checked, including transposes.")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    parser.add_argument("sizes",nargs="*",type=int,metavar="INTEGER")
    args=parser.parse_args()
    if args.check:
        checks()
    if args.sizes:
        if len(args.sizes)!=3:
            parser.error("use k a S, where S=n-a in the original question")
        v, runs, tested=solve(*args.sizes)
        print("Minimum:",v)
        print("One minimizing diagram, decreasing (row length, multiplicity):",runs)
        print("Candidate path counts evaluated:",tested)
    if not args.check and not args.sizes:
        parser.print_help()
