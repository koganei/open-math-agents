"""Minimize the number of paths below a fixed-area boundary in a k by a rectangle.

The area argument is the sum of the k step heights (n-a in MO 331279).
"""
import argparse
from bisect import bisect_right
from collections.abc import Iterator, Sequence
from itertools import combinations
from math import comb


def count_paths(heights: Sequence[int]) -> int:
    """Constant term of the successive binomial-basis sums."""
    coefficients = [1]
    for height in reversed(heights):
        constant = sum(
            c * comb(height + 1, j + 1)
            for j, c in enumerate(coefficients)
        )
        coefficients = [constant] + [-c for c in coefficients]
    return coefficients[0]


def row_heights(columns: Sequence[int]) -> tuple[int, ...]:
    """Convert a histogram indexed by column height into ascending step heights."""
    total = 0
    rows = []
    for multiplicity in reversed(columns[1:]):
        total += multiplicity
        rows.append(total)
    return tuple(rows)


def templates(k: int, max_width: int, max_area: int) -> Iterator[tuple]:
    """Emit base profiles and two distinct empty heights.

    Signatures store (number, total height) for submultisets of the base.
    A collision persists under every extension of that base.
    """
    for lo, hi in combinations(range(k + 1), 2):
        allowed = [d for d in range(k + 1) if d not in (lo, hi)]
        base = [0] * (k + 1)

        def extend(start, signatures, width, area, support):
            yield lo, hi, tuple(base), width, area
            if 2 ** (support + 1) > (k + 2) ** 3:
                return
            for pos in range(start, len(allowed)):
                d = allowed[pos]
                upper = min(k - 1, max_width - width)
                if d:
                    upper = min(upper, (max_area - area) // d)
                expanded = set(signatures)
                for multiplicity in range(1, upper + 1):
                    shifted = {
                        (n + multiplicity, s + d * multiplicity)
                        for n, s in signatures
                    }
                    if expanded & shifted:
                        break
                    expanded.update(shifted)
                    base[d] = multiplicity
                    yield from extend(
                        pos + 1, expanded, width + multiplicity,
                        area + d * multiplicity, support + 1,
                    )
                base[d] = 0

        yield from extend(0, {(0, 0)}, 0, 0, 0)


def candidate_shapes(k: int, a: int, area: int) -> Iterator[tuple[int, ...]]:
    if k == 0:
        yield ()
        return
    for lo, hi, base, width, mass in templates(k, a, area):
        n = a - width
        excess = area - mass - lo * n
        if excess < 0:
            continue
        y, rem = divmod(excess, hi - lo)
        if rem or y > n:
            continue
        columns = list(base)
        columns[lo], columns[hi] = n - y, y
        yield row_heights(columns)


def minimize(k: int, a: int, area: int) -> tuple[int, tuple[int, ...]]:
    if min(k, a, area) < 0 or area > k * a:
        raise ValueError("Require k,a >= 0 and 0 <= area <= k*a.")
    if a < k:
        minimum, transposed = minimize(a, k, area)
        shape = tuple(a - bisect_right(transposed, j) for j in reversed(range(k)))
        return minimum, shape
    return min((count_paths(h), h) for h in candidate_shapes(k, a, area))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("k", "a", "area"):
        parser.add_argument(name, type=int)
    args = parser.parse_args()
    minimum, shape = minimize(args.k, args.a, args.area)
    print("step heights", *shape)
    print("paths below", minimum)
