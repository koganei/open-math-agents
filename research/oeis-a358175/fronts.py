"""Independent exact enumeration of A358175. Requires SymPy for factorization."""
from math import prod
import sys
from sympy import factorint


def walk(n):
    seen = set()
    front = {}
    total = 0
    for i in range(1, n + 1):
        if i <= 3:
            x = i
        else:
            candidates = []
            for p in factorint(total):
                y = front.get(p, p)
                while y in seen:
                    y += p
                front[p] = y
                candidates.append(y)
            x = min(candidates)
        yield i, x, total
        seen.add(x)
        total += prod((p**(e+1)-1)//(p-1) for p,e in factorint(x).items()) - x


if __name__ == "__main__":
    for row in walk(int(sys.argv[1]) if len(sys.argv) > 1 else 13427):
        print(*row)
