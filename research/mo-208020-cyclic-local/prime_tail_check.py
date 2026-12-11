"""Count all lazy words with p-1 zero correlations at two nontrivial prime lengths.

A nonconstant sign word at prime length has invertible rational circulant.
A full-rank minor modulo a prime independently bounds its rational kernel.
Every possible ternary vector in that kernel is then checked over the integers.
"""
from fractions import Fraction
from math import comb


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, int(n**0.5) + 1))


def transforms(p):
    for k in range(100, 3000):
        q = k * p + 1
        if not is_prime(q):
            continue
        z = next(pow(a, k, q) for a in range(2, q) if pow(a, k, q) != 1)
        roots = [pow(z, i, q) for i in range(p)]
        yield q, [[roots[i*j % p] for j in range(p)] for i in range(p)]


def last_kernel(v, tables):
    p = len(v)
    for q, f in tables:
        eig = [sum(x * y for x, y in zip(v, row)) % q for row in f]
        if 0 in eig:
            continue
        # For C_i=sum v_{j+i} w_j, the transform of a delta at i=0 is 1.
        # Taking the inverse transform with the matching reflection gives
        # the one-dimensional kernel for all equations except C_0=0.
        inv = [pow(y, -1, q) for y in eig]
        a = [sum(x * y for x, y in zip(inv, row)) % q for row in f]
        scale = pow(next(x for x in a if x), -1, q)
        a = [x * scale % q for x in a]
        if any(x not in (0, 1, q - 1) for x in a):
            return 0
        w = [0 if x == 0 else 1 if x == 1 else -1 for x in a]
        if all(sum(x * v[(j+i) % p] for j, x in enumerate(w)) == 0 for i in range(1, p)):
            return sum(x != 0 for x in w)
        return 0
    raise ArithmeticError("Need a further prime to certify the one-dimensional kernel")


def run(p):
    mask = (1 << p) - 1
    seen = bytearray(1 << p)
    seen[0] = seen[mask] = 1
    tables = []
    for item in transforms(p):
        tables.append(item)
        if len(tables) == 5:
            break
    counts = {}
    for v in range(1, mask):
        if seen[v]:
            continue
        u = v
        for _ in range(p):
            seen[u] = seen[mask ^ u] = 1
            u = ((u << 1) & mask) | (u >> (p - 1))
        s = last_kernel([1 if v >> j & 1 else -1 for j in range(p)], tables)
        counts[s] = counts.get(s, 0) + 2 * p
    assert sum(counts.values()) == (1 << p) - 2 and all(seen)
    base = Fraction(1, 2**p)
    flat = 2 * base * Fraction(comb(2*p, p), 4**p)
    full = (1 - 2 * base) * base + flat
    missing = sum(2 * count * base**2 / 2**s for s, count in counts.items() if s)
    prefix = full + missing
    print(f"p={p}: P_p={full}, P_(p-1)={prefix}, z_(p-1)={float(full/prefix):.10f}, nonconstant sign words by support {sorted(counts.items())}")
    return full, prefix


if __name__ == "__main__":
    for p in (3, 5, 7, 17, 19):
        full, prefix = run(p)
        if p <= 7:
            # Independent exhaustive profile computation using just integer masks.
            from collections import Counter
            scores = [0, 0]
            for v in range(1 << p):
                words = range(1 << p)
                prof = [()] * (1 << p)
                for i in range(p):
                    prof = [a + ((x ^ v).bit_count(),) for x, a in enumerate(prof)]
                    if i >= p-2:
                        scores[i-p+2] += sum(c*c for c in Counter(prof).values())
                    v = (v >> 1) | ((v & 1) << (p-1))
            assert [Fraction(s, 8**p) for s in scores] == [prefix, full]
