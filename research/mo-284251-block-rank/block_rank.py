"""Exact rank of arbitrary block Pascal truncations under either shift convention.

Requires python-flint. Run this file to reproduce the example and exhaustive
small checks. Indices are (block, local), starting at zero; for size parameter
n, block a has local indices 0 through n-a inclusive, as in the display.
For prose sizes n-a rather than n-a+1, pass n-1 as the size parameter.
"""
from functools import cache
from itertools import combinations
from math import comb
from random import Random
from flint import fmpq_mat


@cache
def binomial(top, bottom):
    return comb(top, bottom) if 0 <= bottom <= top else 0


def indices(n, m):
    if not 0 <= m <= n:
        raise ValueError("expected 0 <= m <= n")
    return [(a, j) for a in range(m+1) for j in range(n-a+1)]


def input_vector(n, m, convention, b, k):
    if convention == "display":
        return [int(d == b+k) for d in range(n+1)]
    return [binomial(t+b, k) for t in range(-m, n+1)]


def observation(n, m, convention, a, j, vector):
    if convention == "display":
        return sum(binomial(j, d-a)*vector[d] for d in range(a, a+j+1))
    return vector[m+j-a]


def block_rank(n, m, rows, cols, convention="display"):
    """Compute rational rank with one exact row reduction per block."""
    if convention not in {"display", "printed"}:
        raise ValueError("choose display or printed")
    if not 0 <= m <= n:
        raise ValueError("expected 0 <= m <= n")
    # Repetitions do not change rank. Sorting is for reproducibility.
    grouped = []
    for selection in (rows, cols):
        groups = [[] for _ in range(m+1)]
        for a, j in sorted(set(selection)):
            if not (0 <= a <= m and 0 <= j <= n-a):
                raise ValueError(f"index outside the matrix: {(a,j)}")
            groups[a].append(j)
        grouped.append(groups)
    selected_rows, selected_cols = grouped
    basis = []
    rank = 0
    for a in range(m+1):
        basis.extend(input_vector(n,m,convention,a,k) for k in selected_cols[a])
        if not basis:
            continue
        rows_here = selected_rows[a]
        data = [[observation(n,m,convention,a,j,v) for j in rows_here] + v for v in basis]
        reduced, nonzero = fmpq_mat(data).rref()
        basis = []
        for row in reduced.tolist()[:nonzero]:
            if any(row[:len(rows_here)]):
                rank += 1
            else:
                basis.append(row[len(rows_here):])
    return rank


def entry(convention, row, col):
    a,j = row
    b,k = col
    if b > a:
        return 0
    if convention == "printed":
        return binomial(j-(a-b),k)
    return binomial(j,k-(a-b))


def direct_rank(rows,cols,convention):
    if not rows or not cols:
        return 0
    return fmpq_mat([[entry(convention,row,col) for col in cols] for row in rows]).rank()


def cut_bound(n, m, rows, cols, convention):
    """Cardinality bound from the states crossing each block boundary."""
    rows,cols = set(rows),set(cols)
    best = min(len(rows),len(cols))
    for cut in range(m+2):
        early_cols = [(b,k) for b,k in cols if b<cut]
        late_rows = [(a,j) for a,j in rows if a>=cut]
        if convention == "display":
            left = {b+k for b,k in early_cols}
            visible = {d for a,j in late_rows for d in range(a,a+j+1)}
        else:
            visible = {j-a for a,j in late_rows}
            left = {t for t in visible if any(t+b>=k for b,k in early_cols)}
        bound = len(rows)-len(late_rows) + len(cols)-len(early_cols) + len(left & visible)
        best = min(best,bound)
    return best


def selections(items):
    return [subset for k in range(len(items)+1) for subset in combinations(items,k)]


def verify():
    total = 0
    rng = Random(284251)
    for n,m in [(0,0),(1,0),(1,1),(2,0),(2,1),(2,2),(5,4),(9,6)]:
        cells = indices(n,m)
        if n<=2:
            possible = selections(cells)
            pairs = ((r,c) for r in possible for c in possible)
        else:
            pairs = ((rng.sample(cells,rng.randrange(len(cells)+1)),
                      rng.sample(cells,rng.randrange(len(cells)+1))) for _ in range(180))
        for rows, cols in pairs:
            for convention in ("display","printed"):
                actual = block_rank(n,m,rows,cols,convention)
                assert actual == direct_rank(rows,cols,convention)
                assert actual <= cut_bound(n,m,rows,cols,convention)
                total += 1
    cells = indices(2,2)
    for convention in ("display","printed"):
        print("original example indices", convention, block_rank(2,2,cells[1:],cells[:-1],convention))
    print("exact direct-rank and cut-bound comparisons",total)
    assert block_rank(1,1,[(1,0)],[(0,1)],"display") == 1
    assert block_rank(1,1,[(1,0)],[(0,1)],"printed") == 0
    for length in (1,3,12):
        examples = [
            ("display",2*length-1,[(length,j) for j in range(length)],
             [(b,length-b) for b in range(length)]),
            ("printed",3*length-1,[(a,a+length-1) for a in range(1,length+1)],
             [(0,k) for k in range(length)]),
        ]
        for rule,n,rows,cols in examples:
            assert block_rank(n,length,rows,cols,rule) == cut_bound(n,length,rows,cols,rule) == 1


if __name__ == "__main__":
    verify()
