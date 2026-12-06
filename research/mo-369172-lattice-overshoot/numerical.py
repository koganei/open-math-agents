"""Check the claimed scales against a direct symmetric Toeplitz Green solve."""
import numpy as np
from scipy.linalg import solve_toeplitz, matmul_toeplitz
from scipy.special import zeta

def check(alpha, n):
    s = 1.0 + alpha
    c = 1.0/(2.0*zeta(s, 1.0))
    L = 2*n - 1
    j = np.arange(L, dtype=float)
    col = np.ones(L)
    col[1:] = -c*j[1:]**(-s)
    source = np.zeros(L)
    source[n-1] = 1
    g = solve_toeplitz((col, col), source)
    assert np.min(g) > 0
    residual = np.max(np.abs(matmul_toeplitz((col, col), g)-source))
    reflection = np.max(np.abs(g-g[::-1]))/np.max(g)
    right_mass = c*np.dot(g, zeta(s, j+1))
    assert residual < 1e-9 and reflection < 1e-8 and abs(right_mass-0.5)<1e-8
    ds = sorted(set([0, 1, n-1, n, 2*n, 8*n, n*n] +
                    [round(2**(k/2)) for k in range(int(2*np.log2(16*n))+1)]))
    ys=[]
    for d in ds:
        r = d+1
        p = c*np.dot(g, (r+j)**(-s))
        shape = n**(alpha/2-1)*r**(-alpha/2) if r<=n else n**alpha*r**(-s)
        if n==1:
            assert abs(p-c*r**(-s)) <= 1e-14
        ys.append(p/shape)
    return min(ys), max(ys), residual, abs(right_mass-.5), len(ds)

if __name__ == '__main__':
    sizes = [1, 2, 3, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048]
    for alpha in (.25, .5, .9, 1., 1.25, 1.5, 1.75, 1.9):
        rows = [check(alpha,n) for n in sizes]
        print(f'alpha={alpha:.2f}  sites={sum(t[4] for t in rows)}  '
              f'H/profile=[{min(t[0] for t in rows):.6g},{max(t[1] for t in rows):.6g}]  '
              f'max residual={max(t[2] for t in rows):.2g}  '
              f'max right-mass error={max(t[3] for t in rows):.2g}')
