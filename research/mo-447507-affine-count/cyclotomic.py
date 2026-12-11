"""Exact integer replay of the affine point count and Kloosterman identity."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict
from math import prod

def cubic_data():
    # Binary quartic x^4-6x^3+7x^2-2x+1, from the discriminant in y for u=1.
    a,b,c,d,e=1,-6,7,-2,1
    I=12*a*e-3*b*d+c*c
    J=72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    D=F(4*I**3-J**2,27)
    assert D==-7168
    assert F(256*I**3,D)==F(-15625,28)
    # In u these identities have degree at most 12. Thirteen distinct
    # integer evaluations certify the well-known binary-quartic formulas.
    for u in range(-6,7):
        b,c,d=-2*u-4,u*u+6,2*u-4
        i=12-3*b*d+c*c
        j=72*c+9*b*c*d-27*d*d-27*b*b-2*c**3
        assert i==u*u*(u*u+24) and j==-2*u*u*(u**4+36*u*u+216)
        assert 4*i**3-j*j==27*(-256*u**4*(u*u+27))
    return I,J,int(D),F(256*I**3,D)

def one_prime(p,S):
    U=range(1,p)
    # Polynomial in X with X^p=1. Nonnegative coefficients are packed into
    # base 2^bits without inter-digit carries, even in the largest four-factor sum.
    bits=5+5*(S+1)*p.bit_length()
    base=1<<bits
    period=base**p-1
    roots=[base**j for j in range(p)]
    def cc(x):
        return sum(((x>>(bits*i))%(1<<bits))*roots[-i] for i in range(p))
    def rational(poly):
        poly %= period
        coef=[(poly>>(bits*i))%(1<<bits) for i in range(p)]
        assert len(set(coef[1:]))==1
        return coef[0]-coef[1]
    def triple(K,u):
        return rational(sum(K[t]*K[-u*t%p]*cc(K[t]) for t in U))
    # K_1(t) is the additive character. Ring multiplication followed by the
    # finite Fourier relation 1+X+...+X^(p-1)=0 is performed exactly.
    K=[0]+roots[1:]
    T={(1,1):1}
    cases=plain=0
    for s in range(1,S+1):
        A=defaultdict(int)
        for (a,b),v in T.items():
            for x in range(p):
                A[a*x%p,b*(1-x)%p]+=v
        T=A
        K=[0]+[sum(K[t*pow(v,-1,p)%p]*roots[v] for v in U)%period for t in U]
        boundary=p**s-2*(p-1)**s+(p-2)**s
        assert boundary==T[0,0]
        main=F((p-2)**(s+1),(p-1)**2)-F((-1)**(s+1),p**(s+1)*(p-1)**2)
        square_error=F(0)
        count_sum=0
        for u in U:
            n=sum(count for (a,b),count in T.items() if (b*(1-a)-u*a)%p==0)
            assert n==boundary+main+F(triple(K,u),p**(s+1))
            if p**s<6000:
                direct=sum((prod(1-x for x in xx)*(1-prod(xx))-u*prod(xx))%p==0
                           for xx in product(range(p),repeat=s))
                assert n==direct
                plain+=1
            if s==1 and p%2:
                discr=(u*(u+4))%p
                assert n==1+(0 if not discr else 1 if pow(discr,(p-1)//2,p)==1 else -1)
            if s==2 and p!=2:
                def chi(a):
                    if a%p==0:return 0
                    return 1 if pow(a,(p-1)//2,p)==1 else -1
                assert n==p-2+sum(chi((x*x-u*x-1)**2-4*x*(1-x)**2) for x in range(p))
                if (u*u+27)%p==0:
                    r=(u-3)*pow(6,-1,p)%p
                    assert (r*r+r+1)%p==0 and n==p-4
                    for x in range(p):
                        assert ((x*x-u*x-1)**2-4*x*(1-x)**2-(x-r)**2*(x*x-10*(r+1)*x+r))%p==0
            if s==2 and p not in (2,7) and u==1:
                E=2+sum((t*t-(x**4-6*x**3+7*x*x-2*x+1))%p==0
                        for x in range(p) for t in range(p))
                assert n==E-4
            count_sum+=n
            square_error+=(n-boundary-main)**2
            cases+=1
        mean=boundary+F((p-2)**(s+1)+(p-2)*(-1)**(s+1),(p-1)**2)
        assert count_sum==(p-1)*mean
        # Exact Mellin isometry and the second moment of the normalized trace.
        Fraw=[K[t]*cc(K[t])%period for t in U]
        eta=F(1,p**s)
        m2=F(rational(sum(Fraw)),p**s)
        m4=F(rational(sum(v*v for v in Fraw)),p**(2*s))
        assert m2==F((p-2)*p+eta,p-1)
        assert square_error==F(p)**(s-2)*(p*m4-(p-eta)*m2**2/(p-1))
    return cases,plain

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    print('Quartic invariants I, J, discriminant, j:',*cubic_data())
    a=b=0
    for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47):
        c,d=one_prime(p,8)
        a+=c;b+=d
    print(f'{a} exact correlations matched the affine point counts, for every nonzero u.')
    print(f'{b} of those counts also matched direct enumeration of all affine tuples.')
    print('All odd-prime quartic counts and singular fibers matched.')
    print('120 means, 120 Kloosterman second moments and 120 point-count moment identities matched.')
    print('All dimensions 1–8 checked at 15 primes through 47.')

