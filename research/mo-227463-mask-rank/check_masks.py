"""Exhaustive exact checks, with binary masks grouped only by row permutation."""
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import factorial
from collections import Counter
from fractions import Fraction
from itertools import product


def rank(rows):
    a = [list(r) for r in rows]
    if not a:
        return 0
    k = 0
    for col in range(len(a[0])):
        pivot = next((i for i in range(k, len(a)) if a[i][col]), None)
        if pivot is None:
            continue
        a[k], a[pivot] = a[pivot], a[k]
        for i in range(k + 1, len(a)):
            if a[i][col]:
                a[i] = [a[k][col]*x - a[i][col]*y for x, y in zip(a[i], a[k])]
        k += 1
    return k


@cache
def distinct_rank(m, codes):
    return rank([[code >> j & 1 for j in range(m)] for code in codes])


def analyze(m, n, rows):
    t = len(rows)
    full = (1 << t) - 1
    def ids(s):
        return [i for i in range(t) if s >> i & 1]
    ranks = [distinct_rank(m, frozenset(rows[i] for i in ids(s))) for s in range(1 << t)]
    deletions = [sum(1 << i for i in u) for u in combinations(range(t), n)]
    density = all(s.bit_count() <= n*ranks[s] for s in range(1 << t))
    def partition(i, classes):
        if i == t:
            return True
        for k, c in enumerate(classes):
            nxt = c | (1 << i)
            if ranks[nxt] == nxt.bit_count() and partition(i+1, classes[:k]+[nxt]+classes[k+1:]):
                return True
            if c == 0:
                break
        return False
    assert density == partition(0, [0]*n)
    explicit = all(any(ranks[s & ~u] < ranks[s] for u in deletions) for s in range(1, 1 << t))
    s = full
    while s:
        u = next((u for u in deletions if ranks[s & ~u] < ranks[s]), None)
        if u is None:
            break
        retained = s & ~u
        s = sum(1 << i for i in ids(s) if ranks[retained | (1 << i)] == ranks[retained])
    assert (s == 0) == explicit
    assert not explicit or density
    return 'all' if explicit else 'mixed' if density else 'none'


def check_size(m, n, t):
    totals = Counter()
    groups = 0
    for rows in combinations_with_replacement(range(1 << m), t):
        result = analyze(m, n, rows)
        ways = factorial(t)
        for count in Counter(rows).values():
            ways //= factorial(count)
        totals[result] += ways
        groups += 1
    assert sum(totals.values()) == 2**(m*t)
    print(f'M={m} N={n} T={t}: {groups} row multisets; all={totals["all"]}, '
          f'mixed={totals["mixed"]}, none={totals["none"]}')


def checked_mixed_example():
    rows = (1, 2, 4, 3, 5, 6)
    assert analyze(4, 2, rows) == 'mixed'
    for z, expected in [(5,6), (Fraction(11,7),5)]:
        x = (0,1,2,3,4,z)
        assert len(set(x)) == 6
        stacked = [[(r >> j & 1)*(1 if i == 0 else x[k]) for k,r in enumerate(rows)]
                   for j in range(4) for i in range(2)]
        assert rank(stacked) == expected
    print('Prior mixed example: every two X-columns independent, stacked ranks 6 and 5.')


def demonstrate_failure_certificate():
    # Three distinct nonzero binary row types, each appearing twice.
    rows = (1, 1, 2, 2, 3, 3)
    assert analyze(3, 3, rows) == 'mixed'
    for a, b, c in product(range(1, 5), repeat=3):
        cols = [(a, 1, 0), (1-a, -1, 0), (b, 0, 1), (1-b, 0, -1),
                (c, 1, 1), (-1-c, -1, -1)]
        if all(rank(triple)==3 for triple in combinations(cols,3)):
            assert all(sum(cols[k][i] for k in range(6) if rows[k] >> j & 1)==0
                       for j in range(3) for i in range(3))
            good = [(1, k, k*k) for k in range(6)]
            stacked = [[good[k][i] * (rows[k] >> j & 1) for k in range(6)]
                       for j in range(3) for i in range(3)]
            if rank(stacked) != 6:
                good = [(1, k, k*k) for k in (0, 1, 2, 3, 4, 6)]
                stacked = [[good[k][i] * (rows[k] >> j & 1) for k in range(6)]
                           for j in range(3) for i in range(3)]
            assert rank(stacked) == 6
            print('Unit-coefficient failure witness. B row codes:', rows, 'X columns:', cols,
                  'good X columns:',good)
            return
    raise AssertionError('missing full-spark witness')


if __name__ == '__main__':
    for dims in [(2,2,3), (3,2,4), (3,2,5), (3,3,4), (3,3,5), (3,3,6)]:
        check_size(*dims)
    checked_mixed_example()
    demonstrate_failure_certificate()
