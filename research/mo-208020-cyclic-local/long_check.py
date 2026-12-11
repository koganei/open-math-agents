"""Independent finite checks with elementary integer arithmetic."""
from collections import Counter
from fractions import Fraction
from math import comb, gcd
from functools import reduce


def divrem(a, b):
    a = list(a)
    q = [0] * max(0, len(a) - len(b) + 1)
    while a and len(a) >= len(b):
        t = len(a) - len(b)
        q[t] = a[-1]  # All denominators here are monic.
        for i, c in enumerate(b):
            a[t + i] -= q[t] * c
        while a and a[-1] == 0:
            a.pop()
    return q, a


def normalized(a):
    g = reduce(gcd, a, 0)
    return [x // g for x in a] if g else a


def prefix_ranks(v):
    basis = {}
    for j in range(len(v)):
        a = v[j:] + v[:j]
        for i in sorted(basis):
            if a[i]:
                b = basis[i]
                a = normalized([b[i] * x - a[i] * y for x, y in zip(a, b)])
        pivot = next((i for i, x in enumerate(a) if x), None)
        if pivot is not None:
            basis[pivot] = a
        yield len(basis)


def main():
    cyclo = {}
    rows = 0
    for n in range(1, 13):
        ds = [d for d in range(1, n + 1) if n % d == 0]
        p = [-1] + [0] * (n - 1) + [1]
        for d in ds[:-1]:
            p, rem = divrem(p, cyclo[d])
            assert not rem
        cyclo[n] = p
        masks = Counter()
        totals = [0] * n
        for v in range(1 << n):
            signs = [1 if v >> j & 1 else -1 for j in range(n)]
            absent = tuple(d for d in ds if not divrem(signs, cyclo[d])[1])
            b = sum(len(cyclo[d]) - 1 for d in absent)
            assert list(prefix_ranks(signs)) == [min(j, n - b) for j in range(1, n + 1)]
            masks[absent] += 1
            rows += n
            if n <= 8:
                words = range(1 << n)
                codes = [0] * (1 << n)
                for m in range(n):
                    for x in words:
                        codes[x] = codes[x] * (n + 1) + (x ^ v).bit_count()
                    totals[m] += sum(q * q for q in Counter(codes).values())
                    v = (v >> 1) | ((v & 1) << (n - 1))
        for s, count in masks.items():
            deg = sum(len(cyclo[d]) - 1 for d in s)
            assert count <= 2 ** (n - deg)
        if n <= 8:
            probs = [Fraction(t, 8**n) for t in totals]
            for m, mass in enumerate(probs, 1):
                assert Fraction(1, 2**n) <= mass <= Fraction(1, 2**m) + Fraction(2**len(ds), 2**n)
            assert probs[-1] <= Fraction(2**len(ds), 2**n)
            if n in [3, 5, 7]:
                assert probs[-1] == (1 - Fraction(2, 2**n)) / 2**n + Fraction(2, 2**n) * Fraction(comb(2*n, n), 4**n)
            print(f"n={n} full probability {probs[-1]}  cyclotomic patterns {len(masks)}")
    print(f"Verified {rows:,} rational prefix ranks through n=12")


if __name__ == "__main__":
    main()
