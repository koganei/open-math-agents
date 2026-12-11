"""Exact diagonal counts and validated saddle comparisons (python-flint 0.9.0)."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import factorial, prod
from flint import arb, arb_series, ctx, fmpz_poly

N=480
# x*d_x log G=sum_{j>=1} H_j(y)x^j. A part (u,v) repeated k
# contributes u to the coefficient of x^(ku)y^(kv), for u,v positive odd.
H=[None]
for j in range(1,N+1):
    terms=[0]*(N+1)
    for k in range(1,j+1):
        if j%k==0 and (j//k)%2:
            for kv in range(k,N+1,2*k):
                terms[kv]+=j//k
    H.append(fmpz_poly(terms))
cols=[fmpz_poly([1])]
diagonal=[1]
for j in range(1,N+1):
    acc=fmpz_poly()
    for i in range(1,j+1):
        acc+=cols[j-i].mul_low(H[i],N+1)
    q=acc//j
    assert j*q==acc, f"non-integral coefficient in row {j}"
    cols.append(q)
    diagonal.append(int(q[j]))

def cycle_types(n,floor=1):
    if n==0:yield ()
    for k in range(floor,n+1):
        for tail in cycle_types(n-k,k): yield (k,)+tail
def burnside(n):
    total=Fraction(0)
    for size in range(n%2,n+1,2):
        target=(n-size)//2
        for L in cycle_types(size):
            z=prod(k**m*factorial(m) for k,m in Counter(L).items())
            ways=[1]+[0]*target
            for k in L:
                for i in range(k,target+1):ways[i]+=ways[i-k]
            total+=Fraction(ways[-1]**2,z)
    assert total.denominator==1
    return int(total)
assert all(diagonal[n]==burnside(n) for n in range(25))
assert diagonal[160]==5608983068819004891972
print(f"Exact logarithmic recurrence through {N} in both coordinates; {(N+1)**2} integer coefficients.")
print("All 25 Burnside comparisons agree. The published n=160 check agrees.")

ctx.prec=192
one=arb(1); C=arb(3).zeta()/4; A=C**(one/3)
m=A**4/(arb.pi()*arb(3).sqrt()*C)
K=(arb(2)**(one/12)*arb_series([-1,1]).zeta()[1].exp()*C**(arb(13)/36)/(arb.pi()*arb(3).sqrt()))
print("n | exact Q_2(n) | normalized local mass / m | exact count / full equivalent")
for n in [20,40,80,120,160,240,320,480]:
    x=arb(n); t=A/x**(one/3); q=(-2*t).exp(); v=q; F=arb(0); stop=2200
    for j in range(1,stop+1):
        F+=v/(j*(1-v)**2)
        v*=q
    # Standard geometric majorant for the positive omitted terms.
    tail=v/((stop+1)*(1-v)**2*(1-q))
    assert tail.upper()<arb(2)**(-150)
    F+=arb(0,tail.upper())
    count=arb(diagonal[n])
    r=count*x**(arb(4)/3)*(-F-2*x*t).exp()/m
    rr=count*x**(arb(49)/36)*(-3*A*x**(arb(2)/3)).exp()/K
    assert min(r.rel_accuracy_bits(),rr.rel_accuracy_bits())>90
    def rounded(a):
        low,high=(float(z) for z in (a.lower(),a.upper()))
        assert f'{low:.9f}'==f'{high:.9f}'
        return f'{low:.9f}'
    print(n,diagonal[n],rounded(r),rounded(rr),sep=" | ")

