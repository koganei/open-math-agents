"""Recompute OEIS A358175 from its definition with Python 3.8+.

All arithmetic is exact. The only shortcut is for a prime running sum:
its least eligible multiple, if unused, is the prime itself.
"""
from math import gcd, isqrt
import sys


def aliquot(x):
    total = 0
    for d in range(1, isqrt(x) + 1):
        if x % d == 0:
            if d != x:
                total += d
            if d != 1 and d*d != x:
                total += x // d
    return total


def walk(n):
    seen = set()
    s = 0
    for i in range(1, n + 1):
        if i <= 3:
            x = i
        elif s not in seen and aliquot(s) == 1:
            x = s
        else:
            x = 1
            while x in seen or gcd(x, s) == 1:
                x += 1
        yield i, x, s
        s += aliquot(x)
        seen.add(x)


if __name__ == "__main__":
    for row in walk(int(sys.argv[1]) if len(sys.argv) > 1 else 13427):
        print(*row)
