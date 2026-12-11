"""Independent integer counts for the first three cyclic zero correlations."""
from functools import lru_cache
from itertools import product
from math import comb, pi, sqrt

@lru_cache(None)
def lazy(m, t):
    return comb(2*m,m+t) if abs(t) <= m else 0

@lru_cache(None)
def bucket_count(ms):
    return sum(lazy(ms[0],t)*lazy(ms[1],t)*lazy(ms[2],t)*lazy(ms[3],t)
               for t in range(-min(ms),min(ms)+1))

def formulas(n):
    den=8**n
    p1=2**n*lazy(n,0)
    p2=2*sum(comb(n,s)*lazy(s,0)*lazy(n-s,0) for s in range(0,n+1,2))
    # Each transition word with an even number of negatives has two sign-word lifts.
    p3=0
    counted=0
    for s in range(0,n+1,2):
        if s==0 or s==n:
            p3+=2*lazy(n,0)
            counted+=1
            continue
        for k in range(1,min(s,n-s)+1):
            runs,rem=divmod(n*comb(s-1,k-1)*comb(n-s-1,k-1),k)
            assert rem==0
            counted+=runs
            ms=tuple(sorted((n-s-k,k,k,s-k)))
            p3+=2*runs*bucket_count(ms)
    assert counted==2**(n-1)
    return den,p1,p2,p3

def brute(n):
    result=[0,0,0,0]
    for w in product((-1,0,1),repeat=n):
        weight=2**w.count(0)
        for v in product((-1,1),repeat=n):
            result[0]+=weight
            for i in range(3):
                if sum(w[j]*v[(j+i)%n] for j in range(n)): break
                result[i+1]+=weight
    return tuple(result)

if __name__=='__main__':
    for n in range(1,8):
        assert formulas(n)==brute(n)
    print('Direct exhaustive weighted agreement at every n=1,...,7 for P1,P2,P3.')
    for n in [8,12,16,24,32,48,64,96,128,192,256]:
        den,p1,p2,p3=formulas(n)
        print(f'n={n:3d}    z0 sqrt(pi n)={p1/den*sqrt(pi*n):.7f}    '
              f'z1 sqrt(pi n)/2={p2/p1*sqrt(pi*n)/2:.7f}    '
              f'z2 sqrt(pi n)/2={p3/p2*sqrt(pi*n)/2:.7f}')

