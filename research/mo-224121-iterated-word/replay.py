"""Exact k=1 check and interval certificate. Only Python's standard library is needed."""
import json
from fractions import Fraction
from pathlib import Path


def product(a, b):
    columns = list(zip(*b))
    return [[sum(x*y for x,y in zip(row,col)) for col in columns] for row in a]


def power(a, k):
    if k == 0:
        return [[int(i==j) for j in range(len(a))] for i in range(len(a))]
    h = power(a,k//2)
    square = product(h,h)
    return product(a,square) if k%2 else square


def combine(*parts):
    return [[sum(row[j] for row in rows) for j in range(len(rows[0]))] for rows in zip(*parts)]


def scale(c, a):
    return [[c*x for x in row] for row in a]


def det(a):
    """Fraction-free Bareiss elimination with row pivoting."""
    a=[row[:] for row in a]
    previous=sign=1
    for k in range(len(a)-1):
        if not a[k][k]:
            pivot=next((i for i in range(k+1,len(a)) if a[i][k]),None)
            if pivot is None:
                return 0
            a[k],a[pivot]=a[pivot],a[k]
            sign=-sign
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                quotient,remainder=divmod(a[i][j]*a[k][k]-a[i][k]*a[k][j],previous)
                assert remainder==0
                a[i][j]=quotient
        previous=a[k][k]
    return sign*a[-1][-1]


def coefficients(values):
    """Interpolate via falling factorials on consecutive integer nodes."""
    answer=[Fraction(0)]*len(values)
    basis=[Fraction(1)]
    for k in range(len(values)):
        for i,b in enumerate(basis):
            answer[i]+=b*values[0]
        values=[y-x for x,y in zip(values,values[1:])]
        if values:
            basis=[(u-k*v)/(k+1) for u,v in zip([0]+basis,basis+[0])]
    assert all(x.denominator==1 for x in answer)
    return list(map(int,answer))


def certificate(a,b):
    c=product(product(a,b),product(b,a))
    d=product(product(b,a),product(a,b))
    w,v=product(c,d),product(d,c)
    e=combine(product(w,v),product(v,w))
    p,q=power(a,8),power(b,8)
    aa,bb=product(p,p),product(q,q)
    def values(x):
        baseline=det(combine(p,scale(x,q)))**2
        proposed=det(combine(aa,scale(x,e),scale(x*x,bb)))
        return baseline,baseline-proposed
    coeff=coefficients([values(x)[1] for x in range(11)])
    for x in [-2,-1,0,1,2,11]:
        assert sum(c*x**i for i,c in enumerate(coeff))==values(x)[1]
    assert coeff[0]==coeff[-1]==0 and coeff[1]>0
    den,gap=values(1)
    assert gap>0
    return coeff,Fraction(gap,den)


if __name__=='__main__':
    data=json.loads((Path(__file__).parent/'witness.json').read_text())
    a,b=data['A'],data['B']
    for matrix in (a,b):
        assert matrix==[list(column) for column in zip(*matrix)]
        assert all(det([row[:k] for row in matrix[:k]])>0 for k in range(1,len(a)+1))
    c,gap=certificate(a,b)
    print('Strictly positive leading principal minors in both integer matrices.')
    print('Relative determinant shortfall:',format(float(gap),'.12g'))
    print('Coefficient signs from degree 0 to degree 10:',' '.join('+' if x>0 else '-' if x<0 else '0' for x in c))
    lower=c[1]+sum(min(x,0) for x in c[2:])
    print('Uniform positive lower certificate on 0 < x <= 1:',lower>0)
    assert lower>0
