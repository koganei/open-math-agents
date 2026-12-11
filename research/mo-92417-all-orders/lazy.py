"""Independent exact-arithmetic checks for the lazy symmetric walk in MO 92417.

Only the displayed logarithms below use rounded arithmetic.  Python 3.11+.
"""
from collections import defaultdict
from decimal import Decimal as D, localcontext
from math import comb, factorial, isqrt

def visits(n, k):
    """Number of labelled length n paths with kth return at the last step."""
    if k == 0 or k > n:
        return int(n == 0 and k == 0)
    q, rem = divmod((1 << k) * k * comb(2*n-k, n), 2*n-k)
    assert not rem
    return q

def enumerate_paths(N):
    layer = {(0, 0): 1}
    checked = 0
    for n in range(1, N+1):
        out = defaultdict(int)
        for (z, k), a in layer.items():
            for y, mult in ((z-1, 1), (z, 2), (z+1, 1)):
                out[y, k+(y == 0)] += mult*a
        layer = out
        assert sum(layer.values()) == 4**n
        for k in range(1, n+1):
            assert layer.get((0, k), 0) == visits(n, k)
            checked += 1
    print(f'Exact path counts matched for {checked} pairs, 1 <= k <= n <= {N}.')

def mass(x, k):
    """Bracket exp(x)*g_k(x) by [a/b,(a+e)/b] with exact integers."""
    n = 2*k
    M = max(n, k+2*x)+136
    b = factorial(M) << (2*M)
    term = visits(n, k)*x**n*(b//(factorial(n) << (2*n)))
    a = term
    while n < M:
        # F_k(n) = 2^(k-2n) k (2n-k-1)! / (n! (n-k)!).
        t = term*x*(2*n-k)*(2*n-k+1)
        term, rem = divmod(t, 4*(n+1)**2*(n+1-k))
        assert rem == 0
        n += 1
        a += term
    # The next ratio is at most x/(n+1-k), hence at most 1/2 from
    # max(2*k,k+2*x) onward. The remaining tail is at most the last term.
    assert 2*x <= M+1-k and (term << 135) < a
    return a, b, term

def table(x):
    assert isqrt(x)**2 == x
    a, b, err = mass(x, 1)
    for k in sorted({isqrt(x)//2, isqrt(x), 2*isqrt(x), x//2, x, 4*x}):
        c, d, e = mass(x, k)
        # The ratio g_k/(k*g_1) cancels the common Poisson exponential.
        ln, ld = c*b, d*k*(a+err)
        un, ud = (c+e)*b, d*k*a
        assert 0 < ln*ud <= un*ld and ((un*ld-ln*ud) << 128) < ln*ud
        with localcontext() as ctx:
            ctx.prec = 60
            cost = D(k*k)/x if k <= x else D(k)*(1+(D(k)/x).ln())
            low, high = -(D(un)/ud).ln(), -(D(ln)/ld).ln()
            assert f'{low:.8f}' == f'{high:.8f}'
            print(f'{x:5} {k:5} {low:18.8f} {cost:17.8f} {low/cost:14.8f}')

if __name__ == '__main__':
    enumerate_paths(90)
    print('Integer brackets for g_k/(k*g_1) have relative width below 2^-128.')
    print('    x     k   -log(g_k/(k*g_1))           cost    -log/cost')
    for x in [64, 256, 1024]:
        table(x)

