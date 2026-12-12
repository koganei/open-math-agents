"""Independent integer counts from row permutations and literal unordered partitions."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import factorial, prod

@cache
def partitions(n, least=1, cap=5):
    if n == 0:
        return ((),)
    return tuple((i,)+tail for i in range(least,min(n,cap)+1)
                 for tail in partitions(n-i,i,cap))

@cache
def allocations(c, cycles, room):
    if not cycles:
        return ((),) if c == 0 else ()
    w, *tail = cycles
    return tuple((j,)+rest for j in range(min(room,c//w)+1)
                 for rest in allocations(c-w*j,tuple(tail),room))

@cache
def fixed(profile, cycles, b, room=None):
    room = (b,)*len(cycles) if room is None else room
    if not profile:
        return int(not any(room))
    if profile[-1] == 1:
        if any(v and w != 1 for v,w in zip(room,cycles)):
            return 0
        return factorial(len(profile))//prod(factorial(v) for v in room)
    return sum(fixed(profile[:-1],cycles,b,tuple(v-u for v,u in zip(room,a)))
               for a in allocations(profile[-1],cycles,b) if all(u<=v for u,v in zip(a,room)))

def cycle_perms(cycles):
    return factorial(sum(cycles))//prod(t**j*factorial(j) for t,j in Counter(cycles).items())

@cache
def unordered(profile,k,b):
    s=sum(cycle_perms(c)*fixed(profile,c,b) for c in partitions(k,1,k))
    assert s % factorial(k) == 0
    return s//factorial(k)

@cache
def literal(profile,k,b):
    rows=tuple(x for x in product(*(range(min(b,v)+1) for v in profile)) if sum(x)==b)
    @cache
    def blocks(rem,start,left):
        if left==0:
            return int(not any(rem))
        return sum(blocks(tuple(a-c for a,c in zip(rem,r)),i,left-1)
                   for i,r in enumerate(rows[start:],start) if all(c<=a for a,c in zip(rem,r)))
    return blocks(profile,0,k)

def arr(p):
    return factorial(sum(p))//prod(map(factorial,p))

def J(p,k,b):
    return Fraction(fixed(p,(1,)*k,b)*factorial(b)**k,arr(p))

def scaled(p,k,b):
    return Fraction(unordered(p,k,b)*factorial(k)*factorial(b)**k,arr(p))

@cache
def remainders(profile,b):
    return {tuple(sorted(v-2*u for u,v in zip(row,profile) if v>2*u))
            for row in product(*(range(min(b,v//2)+1) for v in profile)) if sum(row)==b}

def check(p,k,b):
    d=max(p)
    w=J(p,k,b)
    m=scaled(p,k,b)
    assert 1<=w<=m<=min(w*d**k,prod(map(factorial,p)))
    if k>=2:
        j=k-2
        c=max((J(q,j,b) for q in remainders(p,b)),default=Fraction(0))
        assert m<=w+k*(k-1)*d**j*c*Fraction((d-1)*d,k-1)**b
    return m>w

def main():
    profiles=views=literals=repeats=0
    for n,m in [(1,4),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]:
        for p in partitions(n*m,1,5):
            if max(p)<3: continue
            for k,b in [(n,m),(m,n)]:
                repeats+=check(p,k,b)
                views+=1
                if sum(p)<=12 and len(p)<=6:
                    assert literal(p,k,b)==unordered(p,k,b)
                    literals+=1
            assert unordered(p,n,m)<=unordered(p,m,n)
            profiles+=1
    print(f'{profiles} cap-three through cap-five profiles, {views} orientations, {literals} literal counts.')
    print(f'The repeated-row correction was strictly necessary in {repeats} orientations.')
    for p,n,m in [((3,)*4,3,4),((4,)*5,4,5),((3,)*6+(4,)*3,5,6)]:
        a,b=unordered(p,n,m),unordered(p,m,n)
        print(f'{n} x {m}, {dict(Counter(p))}: unordered counts {a} and {b}.')
        assert a<=b

if __name__=='__main__':
    main()

