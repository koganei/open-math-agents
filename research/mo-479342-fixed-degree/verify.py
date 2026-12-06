"""Certify fixed degrees in Sun's partition-polynomial conjecture (MO 479342).

On each residue class, the coefficient has degree at most the requested degree.
See README.md for the denominator argument that makes the finite checks conclusive.
Only the Python standard library is needed.
"""
from math import comb, factorial, lcm
import hashlib
import sys


def partition_table(max_parts, max_size):
    """table[k][m] counts partitions of m with exactly k positive parts."""
    table = [[1] + [0]*max_size]
    for k in range(1, max_parts+1):
        prev = table[-1]
        row = [0]*(max_size+1)
        for m in range(k, max_size+1):
            row[m] = prev[m-1] + row[m-k]
        table.append(row)
    return table


def independent_table(max_parts, max_size):
    """Euler products with parts at most k, shifted by k."""
    row = [1] + [0]*max_size
    table = [[1] + [0]*max_size]
    for k in range(1, max_parts+1):
        for m in range(k, max_size+1):
            row[m] += row[m-k]
        table.append([0]*k + row[:max_size+1-k])
    return table


def cleared_denominator_row(k, maximum):
    """Extract q^k prod_j (1-q^L)/(1-q^j), then divide by (1-q^L)^k."""
    period = lcm(*range(1,k+1))
    poly = [0]*k + [1]
    for j in range(1,k+1):
        old = poly
        poly = [0]*(len(old)+period-j)
        for t in range(len(poly)):
            value = old[t] if t < len(old) else 0
            if t >= j:
                value += poly[t-j]
            if t >= period and t-period < len(old):
                value -= old[t-period]
            poly[t] = value
    if k >= 2:
        assert len(poly)-1 < k*period
    out = poly[:maximum+1] + [0]*max(0,maximum+1-len(poly))
    for _ in range(k):
        for t in range(period, maximum+1):
            out[t] += out[t-period]
    return out


def turan(table, degree, middle):
    total = 0
    for k in range(1, degree+2):
        ell = degree+2-k
        a, b = table[k], table[ell]
        total += a[middle]*b[middle] - a[middle-1]*b[middle+1]
    return total


def differences(values):
    result = []
    while values:
        result.append(values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    return result


def verify(degree):
    # L is even, hence shifting n by L/2 preserves all residues of 2n-1,2n,2n+1.
    period = lcm(*range(1,degree+2))//2
    # In addition to the coefficients needed for the degree bound, compute two
    # spare evaluations on every progression and check exact extrapolation.
    count = degree+3
    maximum = 2*period*count+1
    table = partition_table(degree+1, maximum)
    small = min(maximum, 400)
    assert [row[:small+1] for row in table] == independent_table(degree+1, small)
    for k in range(1,degree+2):
        assert table[k] == cleared_denominator_row(k, maximum)
    lower = [None]*(degree+1)
    digest = hashlib.sha256()
    max_skips = 0
    for residue in range(1,period+1):
        seq = [turan(table, degree, 2*(residue+period*j)) for j in range(count)]
        coeff = differences(seq[:degree+1])
        for t in (degree+1,degree+2):
            assert seq[t] == sum(comb(t,j)*v for j,v in enumerate(coeff))
        # Positive leading coefficient implies that all forward differences
        # through the true degree are eventually positive on this progression.
        assert coeff[-1] == 0
        # Confirm the predicted leading coefficient of the even-middle polynomial.
        assert coeff[-2]*factorial(degree) == (2*period)**(degree-1)
        skips = 0
        while min(coeff) < 0:
            if coeff[0] < 0:
                raise ValueError(f"counterexample at n={residue+period*skips}, degree={degree}")
            coeff = [a+b for a,b in zip(coeff,coeff[1:])] + [coeff[-1]]
            skips += 1
        max_skips = max(max_skips,skips)
        lower = [v if old is None else min(old,v) for old,v in zip(lower,coeff)]
        digest.update((' '.join(map(str,coeff))+'\n').encode())
    # Opposite parity provides an independent sign check on the asymptotic.
    for residue in {1, max(1,period//2), period}:
        odd = [turan(table, degree, 2*(residue+period*j)+1) for j in range(degree+1)]
        coeff = differences(odd)
        assert coeff[-1] == 0
        assert coeff[-2]*factorial(degree) == -(2*period)**(degree-1)
    return period, max_skips, lower, digest.hexdigest()


if __name__ == '__main__':
    degrees = list(map(int,sys.argv[1:])) if len(sys.argv)>1 else list(range(5,12))
    for degree in degrees:
        if degree < 3:
            raise SystemExit('the verifier expects a degree of at least three')
        period, skips, lower, digest = verify(degree)
        print(f'degree {degree}, progressions {period}, maximum initial shifts {skips}, Newton minima {lower}, sha256 {digest}', flush=True)

