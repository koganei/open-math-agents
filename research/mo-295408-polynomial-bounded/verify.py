"""Independent integer enumeration of bounded ranks and labeled contingency tables."""
from fractions import Fraction
from functools import cache
from math import factorial, prod

def partitions(n, top=None):
    if n == 0:
        yield ()
    else:
        for a in range(min(n, top if top is not None else n), 0, -1):
            for tail in partitions(n-a, a):
                yield (a,)+tail

def allocations(caps, left):
    if not caps:
        if not left:
            yield ()
        return
    for a in range(min(caps[0], left)+1):
        for tail in allocations(caps[1:], left-a):
            yield (a,)+tail

@cache
def tables(rows, cols):
    if not cols:
        return int(not any(rows))
    return sum(tables(tuple(sorted((r-i for r,i in zip(rows, a)), reverse=True)), cols[1:])
               for a in allocations(rows, cols[0]))

def numerator(rows, cols):
    return tables(tuple(sorted(rows, reverse=True)),cols)*prod(map(factorial, rows))

rank_profiles = comparisons = 0
for n in range(1, 21):
    for cols in partitions(n):
        a = [1]
        for f in cols:
            a = [sum(a[j] for j in range(max(0, i-f), min(i+1,len(a)))) for i in range(len(a)+f)]
        assert a == a[::-1]
        for j in range((n+1)//2):
            assert (j+1)*a[j+1] <= (n-j)*a[j]
            comparisons += 1
        rank_profiles += 1

moves = uniform = strict = 0
for n in range(1, 13):
    for cols in partitions(n):
        for rows in partitions(n):
            if len(rows)>4:
                continue
            rows = rows+(0,)*(4-len(rows))
            old = numerator(rows,cols)
            for i,j in {(i,j) for i in rows for j in rows if i>=j+2}:
                new=list(rows)
                new[rows.index(i)]-=1
                new[rows.index(j)]+=1
                val=numerator(new,cols)
                assert val<=old
                strict+=val<old
                moves+=1
        for k in range(1,n+1):
            if n%k:
                continue
            b=n//k
            exact=Fraction(numerator((b,)*k,cols)*prod(map(factorial,cols)),factorial(n))
            bound=Fraction(prod(prod(range(k,k+f)) for f in cols),k**n)
            assert exact<=bound
            uniform+=1
print(f"{rank_profiles} color profiles through total 20; {comparisons} normalized rank comparisons.")
print(f"{moves} balancing transfers on exact tables; {strict} strict decreases.")
print(f"{uniform} balanced matrix counts at or below the exact independent-label bound.")
cols=(3,3,3,3)
print("Four tripled colors, three rows of four:",Fraction(numerator((4,4,4),cols)*6**4,factorial(12)))

