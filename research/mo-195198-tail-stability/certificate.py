"""Exact certificate for MO 195198. Run with Python 3 and python-flint.
See README for the tail coordinates, coverage proof and perturbation argument.
"""
from itertools import product
from math import comb, gcd
from functools import reduce
from fractions import Fraction as F
from random import Random
from flint import fmpz_mpoly_ctx

def det(n, p, q):
    """Signed Cramer numerator by subset expansion. Last bucket absorbs the tail."""
    p = list(p)+[0]*max(0,2*n-1-len(p))
    q = list(q)+[0]*max(0,2*n-1-len(q))
    S = sum(p)+sum(q)
    I = range(1-n, n)
    def entry(i,j):
        if j == 0:
            return sum(p[n-i-1:])-sum(q[n+i-1:])
        if i == j:
            return S
        return -p[j-i-1] if i < j else -q[i-j-1]
    layer = {0:1}
    for i in I:
        nxt = {}
        for mask, value in layer.items():
            for t,j in enumerate(I):
                if mask & (1<<t):
                    continue
                slot = mask | (1<<t)
                v = value*entry(i,j)
                nxt[slot] = nxt.get(slot,0) + (-v if (mask>>t).bit_count()%2 else v)
        layer = nxt
    return layer[(1<<(2*n-1))-1]

def diff(v):
    """Coordinates x,z,u,v,w,r with u,v,w,r equal to MINUS S5,S6,S7,R."""
    x,z,u,v,w,r = v
    T = u+v+w+r
    return (x, -4*x-z, 5*x+2*z-T, -2*x-z+T+u, v-u, w-v, -w)

def width(v):
    d = diff(v)
    return sum(abs(sum(d[i:])) for i in range(4)) + abs(sum(v[2:]))

def meet(A,B,j):
    """Every ray meets the splitting hyperplane at a positive combination."""
    ans = []
    for a,b in product(A,B):
        x,y = diff(a)[j],diff(b)[j]
        assert x*y<0
        z = tuple(abs(y)*i+abs(x)*k for i,k in zip(a,b))
        g = reduce(gcd,z)
        ans.append(tuple(i//g for i in z))
    return ans

def cells():
    unit = [tuple(int(i==j) for i in range(6)) for j in range(6)]
    X = unit[:2]
    # With D3 only u=S5 (up to sign) and the sum v+w+r matter.
    Y = [unit[2],unit[5]]
    P,Q = meet(X,Y,3),meet(X,Y,2)
    yield 'O', X+P
    yield 'B', P+Q
    for a,b in product([-1,1],repeat=2):
        Y = [unit[5]]
        for i in range(3):
            for j in range(i,3):
                t = (0,0)+tuple(int(i<=l<=j) for l in range(3))+(0,)
                if a*(t[2]-t[3])>=0 and b*(t[3]-t[4])>=0:
                    Y.append(t)
        tag = ''.join('+' if i==1 else '-' for i in (a,b))
        yield 'A'+tag, X+[tuple(-i for i in t) for t in Y]
        yield 'C'+tag, Y+meet(X,Y,2)

def instantiate(R, m, v):
    def aggregate(d):
        return d[:m-1]+(sum(d[m-1:]),)
    ds = [aggregate(diff(r)) for r in R]
    assert all(sum(d)==0 for d in ds)
    assert all(min(col)*max(col)>=0 for col in zip(*ds))
    p,q = ([v[i]+sum(max(0,s*d[i])*z for d,z in zip(ds,v[m:]))
            for i in range(m)] for s in (1,-1))
    L = sum(width(t)*z for t,z in zip(R,v[m:]))
    return p,q,L

def cramer(n,p,q):
    """Independent first-step matrix, built one jump at a time.
    Fraction Gaussian elimination gives its determinant and central bias.
    """
    I = list(range(1-n,n))
    k = len(I)
    a = [[0]*(k+1) for _ in I]
    for row,i in enumerate(I):
        for step,law in [(1,p),(-1,q)]:
            for j,mass in enumerate(law,1):
                z = i+step*j
                a[row][row] += mass
                if -n < z < n:
                    a[row][z+n-1] -= mass
                else:
                    a[row][-1] += mass*(1 if z>0 else -1)
    a = [list(map(F,r)) for r in a]
    detA = F(1)
    for j in range(k):
        pivot = a[j][j]
        assert pivot > 0
        detA *= pivot
        a[j] = [x/pivot for x in a[j]]
        for l in range(k):
            if l!=j:
                a[l] = [x-a[l][j]*y for x,y in zip(a[l],a[j])]
    assert 0 < detA <= (sum(p)+sum(q))**k
    return detA,a[n-1][-1]

def compare(n,p,q):
    den,bias = cramer(n,p,q)
    assert den*bias == det(n,p,q)
    return den*bias,bias

def certify(label,R):
    m = 5 if label[0] in 'OB' else 7
    ctx = fmpz_mpoly_ctx.get(tuple(f'x{i}' for i in range(m+len(R))))
    vs = ctx.gens()
    p,q,L = instantiate(R,m,vs)
    S = sum(p)+sum(q)
    if label[0]=='A':
        g = S**2*det(3,p,q)-3*det(4,p,q)
    else:
        g = det((m+1)//2,p,q)
    h = L*S**(m-1)
    count = comb(m+len(R)+m-1,m)-comb(2*m-1,m)
    assert g.total_degree()==m and len(g)==count
    assert min(g.coeffs())>0 and len(h)==count
    rem = 100*g-h
    assert len(rem)>0 and min(rem.coeffs())>0 and len(rem)==count
    # Compare evaluated polynomials to the central solutions on all rays
    # and at two full-dimensional integer points. No sampling is used in
    # the sign proof above.
    test = [tuple(int(i==j) for i in range(len(vs))) for j in range(m,len(vs))]
    test.extend([tuple(1+(i*s+3)%13 for i in range(len(vs))) for s in (5,9)])
    for v in test:
        a,b,l = instantiate(R,m,v)
        S0 = sum(a)+sum(b)
        if label[0]=='A':
            value = S0**2*compare(3,a,b)[0]-3*compare(4,a,b)[0]
        else:
            value = compare((m+1)//2,a,b)[0]
        assert g(*v)==int(value) and value.denominator==1
        assert 100*value >= l*S0**(m-1)>0
    print(f'{label:4} {len(R):3} {count:9} {int(min(g.coeffs())):6} {int(min(rem.coeffs())):11} {len(test):5}',flush=True)
    return count,len(test)

def audit():
    rng = Random(195198)
    for i in range(240):
        m = (4,5,7,8,11,15,26,101)[i%8]
        p = [0]*m
        q = [0]*m
        for _ in range(1+i%13):
            for law in [p,q]:
                law[rng.randrange(m)] += rng.randrange(1,31)
        if i%5==0:
            q = p[:]
        if i%7==0:
            p[-1]+=1
        total = sum(p)+sum(q)
        d = [F(a-b,total) for a,b in zip(p,q)]
        tails = [sum(d[j:]) for j in range(m)]
        kappa = min(sum(max(0,s*t) for t in tails[4:]) for s in (1,-1))
        drift = sum(tails)
        W = sum(map(abs,tails))
        eps = max(abs(compare(n,p,q)[1]) for n in range(1,5))
        assert W <= 222000*eps+5300*abs(drift)+10500*kappa
        # Fixed-barrier aggregation never changes either Dirichlet system.
        for n in range(1,5):
            assert det(n,p,q) == det(n,p[:6]+[sum(p[6:])],q[:6]+[sum(q[6:])])
    print('240 laws through jump size 101. 960 exact first-exit solves and aggregation checks.')

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so that all assertions are checked')
    print('cell rays     terms  min P min(100P-H) tests')
    results = [certify(k,R) for k,R in cells()]
    print('Totals', *map(sum,zip(*results)))
    audit()

