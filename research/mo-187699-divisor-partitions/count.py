"""Exact enumeration and the two divisor-partition approximations in the Lean proof."""
import argparse
from decimal import Decimal, localcontext
from fractions import Fraction
from math import factorial, prod

def enumerate_divisors(n):
    work = n
    factors = []
    p = 2
    while p*p <= work:
        power = 0
        while work%p == 0:
            work //= p
            power += 1
        if power:
            factors.append((p,power))
        p = 3 if p==2 else p+2
    if work>1:
        factors.append((work,1))
    ds = [1]
    for p,e in factors:
        ds = [d*p**i for d in ds for i in range(e+1)]
    return sorted(ds)

def exact(n,ds):
    coefficients = [1]+[0]*n
    for d in ds:
        for j in range(d,n+1):
            coefficients[j] += coefficients[j-d]
    return coefficients[n]

def mixed(n,ds):
    """Return the rational estimate and the finite multiplier from the mixed bound."""
    weight = n.bit_length()
    heavy = tuple(d for d in reversed(ds[1:-1]) if n < weight*d)
    light = tuple(d for d in ds[1:-1] if n >= weight*d)
    k = len(light)
    def residual(i,m):
        if i==len(heavy):
            return m**k
        d = heavy[i]
        return sum(residual(i+1,m-d*j) for j in range(m//d+1))
    estimate = 1+Fraction(residual(0,n),factorial(k)*prod(light))
    multiplier = 1+2**(len(ds)-2)*((1+Fraction(sum(light),n))**k-1)
    return estimate,multiplier

def log_product(n,ds,precision=36):
    """Evaluate the natural logarithm without loss on very small exponential arguments."""
    with localcontext() as ctx:
        ctx.prec=precision+12
        r=len(ds)-2
        if r==0: return Decimal(0)
        R=Decimal(r)
        answer=R*R.ln()-Decimal(factorial(r)).ln()
        for d in ds[1:-1]:
            x=R*d/n
            if x < Decimal(10)**(-precision-4):
                answer-=x.ln()
            else:
                with localcontext() as term:
                    term.prec=precision+12+max(0,-x.adjusted())
                    log_factor=(1-(-x).exp()).ln()
                answer-=log_factor
        ctx.prec=precision
        return +answer

def branch(n,ds):
    t=len(ds)
    return "mixed" if (2**t*(t+1)**2)**2 <= n.bit_length() else "product"

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n",type=int)
    parser.add_argument("--method",choices=("exact","product","mixed","estimate"),default="exact")
    opts=parser.parse_args()
    if opts.n<1: parser.error("n must be positive")
    if opts.n==1: print(1); return
    ds=enumerate_divisors(opts.n)
    mode=branch(opts.n,ds) if opts.method=="estimate" else opts.method
    if mode=="exact":
        print(exact(opts.n,ds))
    elif mode=="product":
        print(f"log(product) = {log_product(opts.n,ds)}")
    else:
        val,scale=mixed(opts.n,ds)
        print(f"mixed estimate = {val}")
        print(f"certified count interval = [{val}, {val*scale}]")

if __name__=="__main__":
    main()
