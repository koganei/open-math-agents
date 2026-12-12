"""Independently enumerate Fiala's clause and ring colorings and check their signatures."""
from collections import Counter
from itertools import product
from random import Random

FREE = -1


def colorings(edges):
    used = {}
    free = []
    for (i, j), color in edges.items():
        a, b = ('row', i), ('col', j)
        used.setdefault(a, 0)
        used.setdefault(b, 0)
        if color == FREE:
            free.append((a, b))
        else:
            bit = 1 << color
            if (used[a] | used[b]) & bit:
                return 0
            used[a] |= bit
            used[b] |= bit

    def visit(todo):
        if not todo:
            return 1
        a, b = min(todo, key=lambda edge: (7 ^ (used[edge[0]] | used[edge[1]])).bit_count())
        rest = todo - {(a, b)}
        ways = 0
        for col in range(3):
            bit = 1 << col
            if (used[a] | used[b]) & bit:
                continue
            used[a] |= bit
            used[b] |= bit
            ways += visit(rest)
            used[a] ^= bit
            used[b] ^= bit
        return ways

    return visit(set(free))


def clause(inputs):
    neighbors = [(0, 1), (0, 2), (0, 3), (1, 3), (2, 3), (2, 4, 5), (1, 4, 5)]
    edges = {(r, c): FREE for r, ns in enumerate(neighbors) for c in ns}
    edges[7, 4] = 0
    edges[8, 5] = 1
    for j, color in enumerate(inputs):
        edges[1 + j, 6 + j] = color
    return edges


def ring(pos, neg):
    length = len(pos)
    edges = {}
    for i, (p, n) in enumerate(zip(pos, neg, strict=True)):
        r, g, a, b = ((tag, i) for tag in 'rgab')
        edges[r, r] = 0
        edges[g, g] = 1
        edges[a, a] = p
        edges[b, b] = n
        for pair in [(r, a), (r, b), (g, b), (g, ('a', (i + 1) % length))]:
            edges[pair] = FREE
    return edges


def census():
    counts = [colorings(clause(bits)) for bits in product(range(2), repeat=3)]
    assert counts == [0, 2, 4, 2, 2, 4, 2, 0], counts
    print('Clause coloring counts on Boolean inputs 000 through 111:', *counts)
    rng = Random(267038)
    total = Counter()
    for length in [1, 2, 3, 4, 5, 8]:
        signals = product(range(3), repeat=2*length) if length <= 3 else [
            tuple([p]*length + [1-p]*length) for p in range(2)
        ] + [tuple(rng.randrange(3) for _ in range(2*length)) for _ in range(128)]
        for row in signals:
            pos, neg = row[:length], row[length:]
            expected = any(pos == (p,)*length and neg == (1-p,)*length for p in range(2))
            observed = colorings(ring(pos, neg))
            assert (observed > 0) == expected, (pos, neg, observed)
            total[expected] += 1
    print(f'Ring signatures checked on {sum(total.values())} inputs: {total[True]} extendible, {total[False]} nonextendible.')


if __name__ == '__main__':
    census()
