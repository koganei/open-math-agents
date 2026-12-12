"""Check the integer count three ways and exercise the finite approximation bounds."""
from decimal import Decimal as D, localcontext
from pathlib import Path
import runpy
from math import comb, expm1, factorial, isqrt, lgamma, log, prod

def divisors(n):
    lower = [j for j in range(1,isqrt(n)+1) if n%j==0]
    return lower + [n//j for j in reversed(lower) if j*j!=n]

def coefficient(n, weights):
    coeff = [0]*(n+1)
    coeff[0] = 1
    for d in weights:
        for j in range(d,n+1):
            coeff[j] += coeff[j-d]
    return coeff

def euler_count(n, weights):
    derivative = [0]*(n+1)
    for d in weights:
        for k in range(d,n+1,d):
            derivative[k] += d
    coeff = [1]
    for j in range(1,n+1):
        v = sum(derivative[k]*coeff[j-k] for k in range(1,j+1))
        assert v%j==0
        coeff.append(v//j)
    return coeff[-1]

def literal_partitions(n, last=1):
    if n==0:
        yield ()
    for k in range(last,n+1):
        for tail in literal_partitions(n-k,k):
            yield (k,)+tail

def geometric(t,d,cap):
    return sum((-t*d*i).exp() for i in range(cap+1))

def log_model(n, inner):
    r = len(inner)
    if not r:
        return 0.0
    return r*log(r)-lgamma(r+1)-sum(log(-expm1(-r*d/n)) for d in inner)

def binary_power_counts(limit):
    """Newton coefficients for the restricted binary partitions of b*2^j."""
    coeff=[1]
    for j in range(1,limit+1):
        terms=[sum(coeff[i]*comb(h,i-h)*(1<<(2*h-i))
                   for i in range(h,min(2*h,len(coeff)-1)+1))
               for h in range(len(coeff))]
        coeff=[a+b for a,b in zip(terms+[0],[0]+terms)]
        yield coeff[0]+coeff[1]

def run():
    prefix=[1,2,2,4,2,8,2,10,5,11,2,45,2,14,14,36]
    calculator=runpy.run_path(str(Path(__file__).with_name("count.py")))
    raw_tables=0
    for n in range(1,401):
        ds=divisors(n)
        cc=coefficient(n,ds)[-1]
        assert cc==euler_count(n,ds)
        if n<=len(prefix): assert cc==prefix[n-1]
        if n<=27:
            raw=list(literal_partitions(n))
            raw_tables+=len(raw)
            assert cc==sum(all(n%d==0 for d in row) for row in raw)
        assert calculator["enumerate_divisors"](n)==ds
        if n>1:
            val,scale=calculator["mixed"](n,ds)
            assert val<=cc<=val*scale
            assert abs(float(calculator["log_product"](n,ds))-log_model(n,ds[1:-1]))<1e-8
            correction=1+sum(coefficient(n,ds[1:-1]))
            assert cc==correction
            vol=D(n)**len(ds[1:-1])/D(factorial(len(ds)-2)*prod(ds[1:-1]))
            assert cc-1>=vol
    print(f'Divisor coin recurrence and logarithmic-derivative enumeration agree at all 400 inputs. Exhaustively filtered {raw_tables} ordinary partitions through 27.')
    print('All 399 nontrivial inputs satisfy the explicit mixed-volume certificate. The product evaluator matches the independent floating-point computation.')
    cases=0
    with localcontext() as ctx:
        ctx.prec=48
        for n in range(3,121):
            ds=divisors(n)[1:-1]
            if not ds: continue
            exact=sum(coefficient(n,ds))
            for mask in range(2**len(ds)):
                if len(ds)>8 and mask%19: continue
                H=[d for i,d in enumerate(ds) if mask>>i&1]
                L=[d for i,d in enumerate(ds) if not (mask>>i&1)]
                l,h=len(L),len(H)
                t=D(l)/n
                Z=prod(geometric(t,d,n//d) for d in H)
                ratio=D(exact)*factorial(l)*prod(L)/(D(n)**l*Z)
                upper=(t*sum(L)).exp()
                for x in (D('0.125'),D('0.4'),D('0.5')):
                    lower=(-2*l*x*x).exp()*(1-2**h*(-l*x/2).exp())
                    assert lower-D('1e-40')<=ratio<=upper+D('1e-37')*max(upper,1)
                    cases+=1
    print(f'{cases} two-sided finite bounds checked on independent large/small divisor splits.')
    for n in (60,360,2520,27720,55440,2**16,2**18):
        ds=divisors(n)
        exact=coefficient(n,ds)[-1]
        print(f'n={n}, tau={len(ds)}, log(exact / full product)={log(exact)-log_model(n,ds[1:-1]):.8f}')
    max_power=128
    for j,count in enumerate(binary_power_counts(max_power),1):
        n=2**j
        ds=[2**k for k in range(j+1)]
        if j<=15:
            assert count==coefficient(n,ds)[-1]
        if j in (16,32,64,128):
            print(f'n=2^{j}, exact binary-partition log(exact / full product)={log(count)-log_model(n,ds[1:-1]):.8f}')
if __name__=='__main__':
    run()
