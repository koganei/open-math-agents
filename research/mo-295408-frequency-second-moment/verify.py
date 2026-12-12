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


# Enumerate actual permutations, independently of the cycle-insertion recurrence in Lean.
from collections import Counter
from itertools import permutations
from math import comb

@cache
def cycle_types(f):
    sizes=Counter()
    for perm in permutations(range(f)):
        unseen=set(range(f))
        ls=[]
        while unseen:
            i=next(iter(unseen))
            length=0
            while i in unseen:
                unseen.remove(i)
                i=perm[i]
                length+=1
            ls.append(length)
        sizes[tuple(sorted(ls,reverse=True))]+=1
    return sizes

@cache
def group_types(cols):
    if not cols:
        return {():1}
    result=Counter()
    for a,ca in cycle_types(cols[0]).items():
        for b,cb in group_types(cols[1:]).items():
            result[tuple(sorted(a+b,reverse=True))]+=ca*cb
    return result

@cache
def fixed(ls,rows):
    if not ls:
        return Fraction(1)
    l=ls[0]
    if l==1: # Every remaining cycle consists of one position.
        return Fraction(1)
    S=sum(rows)
    ans=Fraction(0)
    for j,a in enumerate(rows):
        if a<l:continue
        after=rows[:j]+(a-l,)+rows[j+1:]
        ans+=Fraction(comb(a,l),comb(S,l))*fixed(ls[1:],tuple(sorted(after,reverse=True)))
    return ans

profiles=events=0
for n in range(1,13):
    for cols in partitions(n):
        if cols[0]>6: continue
        dist=group_types(cols)
        for k in range(1,n+1):
            if n%k:continue
            b=n//k
            Z=Q=0
            turn=Fraction(0)
            for cycles,multiplicity in dist.items():
                W=multiplicity*k**len(cycles)
                Z+=W
                Q+=W*sum(comb(j,2) for j in cycles)
                turn+=multiplicity*fixed(cycles,(b,)*k)
                events+=1
            exact=Fraction(numerator((b,)*k,cols)*prod(map(factorial,cols)),factorial(n))
            assert turn==exact
            assert Q*(k+1)==Z*sum(comb(f,2) for f in cols)
            assert Z==prod(prod(range(k,k+f)) for f in cols)
            profiles+=1
print(f'{profiles} exact permutation-cycle expansions equal independently counted tables; {events} cycle types across these tests.')
# Compare normalized removal with direct evaluation from factorials and rising products.
def falling(n, length):
    return prod(range(n-length+1, n+1))

@cache
def normalized_words(k, cols):
    labels = Fraction(factorial(sum(cols)), prod(factorial(f) for f in cols))
    iid = prod(Fraction(prod(range(k, k+f)), k**f) for f in cols)
    return labels * iid

removals = rectangles = 0
for total in range(4, 19):
    for b in range(1, total//4+1):
        if total % b:
            continue
        k = total//b-2
        for cols in partitions(total):
            whole = normalized_words(k, cols)
            caps = tuple(f//2 for f in cols)
            possible = Fraction(0)
            sat = tuple(Fraction(f,k+f-1) for f in cols)
            for block in allocations(caps,b):
                rest = tuple(f-2*a for f,a in zip(cols,block))
                ratio = normalized_words(k,rest)/whole
                direct = Fraction(k**(2*b),falling(total,2*b))
                direct *= prod(Fraction(falling(f,2*a),falling(k+f-1,2*a)) for f,a in zip(cols,block))
                assert ratio == direct
                assert ratio*b**(2*b) <= prod(p**(2*a) for p,a in zip(sat,block))
                possible += ratio
                removals += 1
            geometric = prod(1/(1-p*p/2) for p in sat)
            assert possible*b**(2*b) <= 2**b * geometric
            rectangles += 1
print(f'{removals} exact duplicate-block removal ratios and {rectangles} geometric bounds on frequency profiles of total size up to 18.')

n = 16384
m = n+1
heavy = 2*n
N = n*m
moment = N + heavy*(heavy-1)
assert moment <= 5*N and 512+2048*5 <= n
assert 66+512*heavy > n and 2*heavy**4*n > m
assert factorial(heavy)*factorial(n) > (n+1)**(n-1)
assert N-heavy > max(2*n+1,m+1)
print('Adjacent 16384 by 16385 example, one color occurring 32768 times: passes the second-moment test with D=5 and fails the maximum-frequency, far, factorial and dominant-color tests.')
