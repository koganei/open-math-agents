"""Independent exact checks for the quartic band. Python 3, no dependencies."""
from functools import lru_cache
from hashlib import sha256
from math import comb, factorial, lcm


def product(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b):
                out[i+j] += u*v
    return out


@lru_cache(None)
def denominator(k, j):
    if j:
        q = denominator(k, j-1)
        alternate = [(-v if z % 2 else v) for z, v in enumerate(q)]
        return tuple(product(q, alternate)[::2])
    q = [1]
    for part in range(1, k+1):
        q = [a-b for a, b in zip(q+[0]*part, [0]*part+q)]
    return tuple(q)


@lru_cache(None)
def unrestricted_row(m, k):
    """Coefficient of x^(m-k) in 1/prod(1-x^j), by repeated parity extraction."""
    n, r, j = m-k, [1], 0
    if n < 0:
        return 0
    while n:
        q = denominator(k, j)
        alternate = [(-v if z % 2 else v) for z, v in enumerate(q)]
        r = product(r, alternate)[n % 2::2]
        n //= 2
        j += 1
    return r[0] if r else 0


def determinant(m, i, entry):
    return sum(entry(m, a+1)*entry(m, i-a+1) - entry(m-1, a+1)*entry(m+1, i-a+1)
               for a in range(i+1))


def diff(values, order):
    for _ in range(order):
        values = [b-a for a, b in zip(values, values[1:])]
    return values[0]


def main():
    # This recurrence builds partitions by the multiplicity of their largest allowed part.
    nmax = 8000
    rows = [[int(n == 0) for n in range(nmax+1)]]
    for k in range(1, 17):
        v = rows[-1].copy()
        for n in range(k, len(v)):
            v[n] += v[n-k]
        rows.append(v)

    def excess(n, k):
        return rows[k][n] if n >= 0 else 0

    def small(m, k):
        return excess(m-k, k)

    def backward(n, k, h):
        return sum((-1)**j * comb(h, j)*excess(n-j, k) for j in range(h+1))

    for n in range(nmax+1):
        assert backward(n, 2, 1) >= 0
        assert 6*backward(n, 3, 1) >= n-6
        assert backward(n, 3, 2) <= 1
        assert backward(n, 4, 2) <= n+64
        assert 240*backward(n, 5, 2) <= (n+64)**2
    print('small-row inequalities:',5*(nmax+1))

    for k in range(1, 12):
        for n in [*range(0, 120), 300, 1023, 8000]:
            assert unrestricted_row(n, k) == small(n, k)
    print('parity extraction vs coin recurrence:',11*123)

    # Exercise both parities in the exact top-difference formula.
    count = 0
    for i in range(1, 8):
        p = lcm(2, *range(1, i+2))
        for b in range(2, min(p+2,122)):
            values = [determinant(b+p*t, i, small) for t in range(i+1)]
            assert factorial(i)*diff(values, i-1) == (-1)**b * p**(i-1)
            assert diff(values, i) == 0
            count += 1
    print('exact signed leading differences and next zeros:',count)

    digest = sha256()
    cases = 0
    for i in range(1, 14):
        start = 2+256*(i+2)**4
        for m in [start, start+2, start+20, 2**40*(i+2)**12]:
            answer = determinant(m, i, unrestricted_row)
            assert answer > 0
            digest.update(f'{i},{m},{answer}\n'.encode())
            cases += 1
    print('large even-index coefficients:',cases)
    print('sha256 of degree, index and coefficient triples:',digest.hexdigest())


if __name__ == '__main__':
    main()

