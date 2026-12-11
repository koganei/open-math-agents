"""Independent exact checks via Burnside's lemma and the multivariate Euler product."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import factorial, prod, exp, sinh, log, expm1

def cycle_types(n, floor=1):
    if not n:
        yield ()
    for k in range(floor, n + 1):
        for tail in cycle_types(n-k, k):
            yield (k,)+tail

@cache
def orbit_terms(n):
    out=[]
    for size in range(n%2,n+1,2):
        target=(n-size)//2
        for lengths in cycle_types(size):
            centralizer=prod(k**v*factorial(v) for k,v in Counter(lengths).items())
            f=[1]+[0]*target
            for k in lengths:
                for j in range(k,target+1):
                    f[j]+=f[j-k]
            out.append((f[target],centralizer))
    return out

def burnside(r,n):
    v=sum(Fraction(c**r,z) for c,z in orbit_terms(n))
    assert v.denominator==1
    return int(v)

def euler(r,n):
    counts={(0,)*r:1}
    for v in product(range(1,n+1,2),repeat=r):
        for w in product(*(range(x,n+1) for x in v)):
            counts[w]=counts.get(w,0)+counts.get(tuple(y-x for x,y in zip(v,w)),0)
    return counts.get((n,)*r,0)

tests=0
for r,m in [(1,27),(2,22),(3,12),(4,6)]:
    for n in range(m+1):
        assert burnside(r,n)==euler(r,n)
        tests+=1
    print(f"dimension {r} at n={m}: Q={burnside(r,m)}")
print(tests,"exact diagonal counts agree")

# Check the anisotropic finite geometric logarithm by both factorizations.
# Each state allows multiplicities from 0 to n. The first sum is finite.
# In the log series, the remainder after K is bounded by n**r times
# an exponential geometric tail with the smallest possible price.
checks=0
for a in ((.8,),(.6,1.2),(.7,1.,1.3)):
    for n in (2,4,7,10):
        t=n**(-1/(1+len(a)))
        direct=0.
        for v in product(range(1,2*n,2),repeat=len(a)):
            x=t*sum(i*j for i,j in zip(a,v))
            direct+=log(-expm1(-(n+1)*x))-log(-expm1(-x))
        K=200
        def odds(x):
            return exp(-x)*(-expm1(-2*n*x))/(-expm1(-2*x))
        series=sum((prod(odds(k*t*x) for x in a)-prod(odds(k*(n+1)*t*x) for x in a))/k for k in range(1,K+1))
        bound=n**len(a)*exp(-(K+1)*t*sum(a))/((K+1)*(-expm1(-t*sum(a))))
        assert abs(direct-series)<=bound+2e-12*(1+direct)
        checks+=1
print(checks,"anisotropic log sums agree to the stated numerical tolerance")

