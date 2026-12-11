"""Compare multiset partitions through two independent enumerations."""
from functools import cache
from itertools import product
from math import factorial


def partitions(n, at_most=None):
    if n == 0:
        yield ()
        return
    for head in range(min(n, n if at_most is None else at_most), 0, -1):
        for rest in partitions(n - head, head):
            yield (head,) + rest


def minority_count(profile, k, b):
    """Unordered nonempty minority blocks of size at most b, with at most k blocks."""
    empty = (0,) * len(profile)
    table = {(empty, 0): 1}
    blocks = [v for v in product(*(range(x+1) for x in profile)) if 0 < sum(v) <= b]
    for v in blocks:
        extra = {}
        for (used, length), ways in table.items():
            cap = min([k-length] + [(p-u)//a for p,u,a in zip(profile,used,v) if a])
            for multiplicity in range(1,cap+1):
                key = tuple(u+multiplicity*a for u,a in zip(used,v)),length+multiplicity
                extra[key] = extra.get(key,0)+ways
        for key,ways in extra.items():
            table[key] = table.get(key,0)+ways
    return sum(table.get((profile,i),0) for i in range(k+1))


def direct_orbits(profile,k,b):
    """Burnside on original full blocks. Every cycle receives one actual b-submultiset."""
    assert sum(profile) == k*b
    candidates = tuple(v for v in product(*(range(min(x,b)+1) for x in profile)) if sum(v)==b)
    numerator = 0
    for cycle in partitions(k):
        @cache
        def assign(i,remaining):
            if i == len(cycle):
                return int(not any(remaining))
            size = cycle[i]
            return sum(assign(i+1,tuple(a-size*x for a,x in zip(remaining,v))) for v in candidates
                       if all(size*x<=a for a,x in zip(remaining,v)))
        centralizer=1
        for size in set(cycle):
            r=cycle.count(size)
            centralizer *= size**r * factorial(r)
        numerator += (factorial(k)//centralizer)*assign(0,profile)
    assert numerator % factorial(k)==0
    return numerator//factorial(k)


def check():
    comparisons=0
    for n in range(1,5):
        for m in range(n+1,8):
            for t in range(min(max(2*n+1,m+1),n*m,7)+1):
                for shape in partitions(t):
                    full=(n*m-t,)+shape
                    a,b=minority_count(shape,n,m),minority_count(shape,m,n)
                    assert (a,b)==(direct_orbits(full,n,m),direct_orbits(full,m,n))
                    assert a<=b
                    comparisons+=1
    print(f"{comparisons} dimension/profile comparisons agreed with independent Burnside counts.")
    for n,m,shape in [(6,7,(4,4,5)),(8,13,(5,6,6)),(10,11,(7,7,7)),(12,13,(8,8,9)),(10,21,(6,7,9)),(12,31,(10,11,11))]:
        a,b=minority_count(shape,n,m),minority_count(shape,m,n)
        assert a<b and sum(shape)==max(2*n+1,m+1)
        print(f"{n} x {m}, profile {(n*m-sum(shape),)+shape}: {a:,} <= {b:,} (gap {b-a:,})")

if __name__=="__main__":
    check()

