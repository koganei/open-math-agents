"""Exact finite-N moments for MO 419941 using rational arithmetic.

Run without arguments for independent tests, or pass a JSON file containing
[A, B, C, D] and a truncation order. Entries may be integers or strings such
as "1/3". For a complex entry use [real, imaginary], with rational components.
The estimate uses moments of orders 0 through order-1.
"""
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import permutations, product
from math import factorial, prod
import json
import sys

@dataclass(frozen=True)
class Gaussian:
    """A rational real part and a rational imaginary part."""
    re: Q
    im: Q

    def __add__(self, other):
        if isinstance(other, Gaussian):
            return Gaussian(self.re + other.re, self.im + other.im)
        return Gaussian(self.re + other, self.im)

    __radd__ = __add__

    def __mul__(self, other):
        if isinstance(other, Gaussian):
            return Gaussian(self.re*other.re - self.im*other.im,
                            self.re*other.im + self.im*other.re)
        return Gaussian(self.re*other, self.im*other)

    __rmul__ = __mul__

    def __truediv__(self, real):
        return Gaussian(self.re/real, self.im/real)

    def __bool__(self):
        return bool(self.re or self.im)

    def __str__(self):
        return str(self.re) + (' + ' if self.im >= 0 else ' - ') + str(abs(self.im)) + 'i'


def rational_entry(x):
    return Gaussian(Q(x[0]), Q(x[1])) if isinstance(x, list) and len(x) == 2 else Q(x)


def divide_real(value, denominator):
    return value / denominator if isinstance(value, Gaussian) else Q(value, denominator)


def abs_upper(value):
    return abs(value.re) + abs(value.im) if isinstance(value, Gaussian) else abs(value)


ONE = {(): 1}


def add_term(poly, powers, coeff):
    if coeff:
        key = tuple(sorted(powers))
        poly[key] += coeff
        if not poly[key]:
            del poly[key]


def mul(p, q):
    result = defaultdict(int)
    for a, u in p.items():
        for b, v in q.items():
            add_term(result, a + b, u*v)
    return dict(result)


def determinant(rows, cols, n):
    terms = {}
    for perm in permutations(cols):
        sign = (-1)**sum(a > b for i, a in enumerate(perm) for b in perm[i+1:])
        terms[tuple(sorted(n*i+j for i, j in zip(rows, perm)))] = sign
    return terms


def cleared_trace(matrices):
    A, B, C, D = matrices
    n = len(A)
    if any(len(M) != n or any(len(row) != n for row in M) for M in matrices):
        raise ValueError("all four matrices must be square with the same dimension")
    ix = range(n)
    det = determinant(ix, ix, n)
    h = defaultdict(int)
    for i, ell in product(ix, repeat=2):
        # adj(Z)[ell,i] is the cofactor at row i, column ell.
        minor = determinant([r for r in ix if r != i], [c for c in ix if c != ell], n)
        sign = (-1)**(i+ell)
        for j, k in product(ix, repeat=2):
            factor = sign * (A[i][j]*B[k][ell] + C[i][j]*D[k][ell])
            if factor:
                for powers, weight in minor.items():
                    add_term(h, powers + (j*n+k,), factor*weight)
    return det, dict(h)


def moments(matrices, count):
    det, h = cleared_trace(matrices)
    d, p = ONE, ONE
    for m in range(count):
        # All keys in d have degree nm, so the common (nm)! cancels.
        weights = {a: v * prod(factorial(e) for e in Counter(a).values()) for a, v in d.items()}
        bottom = sum(weights[a] * v for a, v in d.items())
        top = sum(weights[a] * p.get(a, 0) for a in d)
        yield divide_real(top, bottom)
        if m+1 < count:
            d, p = mul(d, det), mul(p, h)


def matrix_unit(n, i, j):
    return [[int((r,c) == (i,j)) for c in range(n)] for r in range(n)]


def su2_moments(matrices, count):
    # Haar SU(2) has U=[[a,b],[-conj(b),conj(a)]]. The phases are
    # independent uniform, and |a|^2 is uniform on [0,1]. A global
    # phase cancels from the two traces, giving the U(2) law as well.
    A, B, C, D = matrices
    u = [[(0,1), (2,1)], [(3,-1), (1,1)]]
    h = defaultdict(int)
    for i, j, k, ell in product(range(2), repeat=4):
        s, us = u[j][k]
        t, ut = u[i][ell]
        add_term(h, (s,t^1), us*ut*(A[i][j]*B[k][ell] + C[i][j]*D[k][ell]))
    p = ONE
    for m in range(count):
        moment = Q(0)
        for a, v in p.items():
            counts = Counter(a)
            if counts[0] == counts[1] and counts[2] == counts[3]:
                x, y = counts[0], counts[2]
                moment += v*Q(factorial(x)*factorial(y), factorial(x+y+1))
        yield moment
        if m+1 < count:
            p = mul(p, h)


def two_moments(matrices):
    # Collins–Śniady at orders one and two, evaluated using matrix traces.
    A, B, C, D = matrices
    n = len(A)
    def tr(M):
        return sum(M[i][i] for i in range(n))
    def tr2(M, L):
        return sum(M[i][j]*L[j][i] for i,j in product(range(n), repeat=2))
    pairs = [(A,B), (C,D)]
    mean = Q(sum(tr(X)*tr(Y) for X,Y in pairs), n)
    second = Q(0)
    for (X,Y),(Z,W) in product(pairs, repeat=2):
        x, y, z, w = tr(X)*tr(Z), tr(Y)*tr(W), tr2(X,Z), tr2(Y,W)
        second += Q(x*y + z*w - Q(z*y + x*w, n), n*n-1)
    return [1, mean, second]


def tests():
    count = 0
    for n in (1,2,3,4):
        e = matrix_unit(n,0,0)
        inputs = [e]*4
        order = {1:12,2:12,3:6,4:4}[n]
        target = [Q(2**m*factorial(m)*factorial(n-1), factorial(n+m-1)) for m in range(order)]
        assert list(moments(inputs, order)) == target
        count += order
    e, f = matrix_unit(2,0,0), matrix_unit(2,1,1)
    assert list(moments([e,e,e,f], 13)) == [1]*13
    count += 13
    for seed in range(4):
        for n in (2,3):
            matrices = [[[(7*(i+1)*(j+1)+3*t+seed*(1+i+t*j)+j*t)%7 - 3
                for j in range(n)] for i in range(n)] for t in range(4)]
            k = 8 if n == 2 else 3
            actual = list(moments(matrices,k))
            assert actual[:3] == two_moments(matrices)
            if n == 2:
                assert actual == list(su2_moments(matrices,k))
            count += k
    # Complex nonsymmetric data. SU(2) phase extraction integrates the original
    # conjugate entries and never uses the adjugate or the determinant pair.
    complex_case = [[[Gaussian(Q(i+j+t+1,3), Q(2*i-j*t+1,2)) for j in range(2)]
                     for i in range(2)] for t in range(4)]
    assert list(moments(complex_case, 7)) == list(su2_moments(complex_case, 7))
    count += 7
    print(f"{count} exact moments matched across rank-one beta laws, shared-row normalization, "
          "SU(2) phase integration and first/second Weingarten moments.")


if __name__ == '__main__':
    if len(sys.argv) == 1:
        tests()
    else:
        if len(sys.argv) != 3:
            raise SystemExit('usage: python3 moments.py matrices.json order')
        with open(sys.argv[1]) as data:
            matrices = [[[rational_entry(v) for v in row] for row in M] for M in json.load(data)]
        order = int(sys.argv[2])
        if order < 0:
            raise ValueError('order must be nonnegative')
        _, h = cleared_trace(matrices)
        bound = sum(abs_upper(x) for x in h.values())
        values = list(moments(matrices, order))
        estimate = sum((v/factorial(m) for m,v in enumerate(values)), Q(0))
        print('moments:', ', '.join(map(str,values)))
        print('Taylor partial sum:', estimate)
        if bound < order+1:
            error = Q(bound**order, factorial(order)) / (1-Q(bound, order+1))
            print('rigorous absolute error at most:', error)
        else:
            print('rigorous absolute error at most exp(K) minus its order-term Taylor sum, K =', bound)

