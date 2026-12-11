"""Numerical cross-check of the two Euler products. Lean supplies the proof."""
from decimal import Decimal as D, getcontext
getcontext().prec=54

def zeta3():
    # Apéry's rapidly convergent series, independent of the singular expansion.
    from math import comb
    return D(5)/2*sum(D((-1)**(j-1))/(j**3*comb(2*j,j)) for j in range(1,101))

def main():
    expected=D('-0.16542114370045092921391966024278064276403638033520')+D(2).ln()/12
    print('    t             Euler finite part             difference from classical constant')
    for denom in (4,8,16,32,64,128,256):
        t=D(1)/denom
        q=(-2*t).exp()
        a=b=D(0)
        qj=q
        # The analytic tails are exponentially small once 2*t*j exceeds 100.
        for j in range(1,50*denom+1):
            a+=qj/(j*(1-qj)**2)
            b-=j*(1-qj).ln()
            qj*=q
        assert abs(a-b)<D('1e-34')
        finite=a-zeta3()/(4*t*t)-t.ln()/12
        error=finite-expected
        assert abs(error)<t*t/400
        print(f'  1/{denom:<4}     {finite: .16f}                {error: .6e}')
    print('Both series agreed within 1e-34 at every temperature.')

if __name__=='__main__':
    main()

