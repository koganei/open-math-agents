"""Exact sparse multiset counts from pointing a block, checked against two separate enumerators."""
from functools import cache
from itertools import combinations, permutations
from math import comb, factorial

@cache
def partitions(k, b, h):
    """h doubled colors and k*b-2*h singleton colors, all blocks unordered."""
    N = k * b
    s = N - 2*h
    if min(h, s) < 0:
        return 0
    if k < 2:
        return 1
    pointed = 0
    for j in range(min(h, b//2)+1):
        for l in range(min(h-j, b-2*j)+1):
            p = b-2*j-l
            if p <= s:
                pointed += comb(h,j)*comb(h-j,l)*comb(s,p)*partitions(k-1,b,h-j-l)
    if b <= h:
        pointed += comb(h,b)*partitions(k-2,b,h-b)
    assert pointed % k == 0
    return pointed//k

@cache
def ordered_fixed(k,b,r):
    f=k*b-2*r
    if min(f,r)<0: return 0
    if k==0: return int(r==0)
    return sum(comb(r,j)*comb(f,b-2*j)*ordered_fixed(k-1,b,r-j)
               for j in range(min(r,b//2)+1) if b-2*j<=f)

@cache
def fixed(k,b,r):
    """Fixed labeled block partitions of an involution with r transpositions."""
    total=0
    for u in range(min(k//2,r//b)+1):
        num=factorial(r)//factorial(r-u*b)*2**((b-1)*u)*ordered_fixed(k-2*u,b,r-u*b)
        den=factorial(b)**u*factorial(u)*factorial(k-2*u)
        assert num%den==0
        total+=num//den
    return total

def burnside(k,b,h):
    s=sum(comb(h,r)*fixed(k,b,r) for r in range(h+1))
    assert s%2**h==0
    return s//2**h

def brute(k,b,h):
    n=k*b
    palette=[x for x in range(h) for _ in range(2)]+list(range(h,n-h))
    def blocks(rest,acc):
        if not rest:
            yield tuple(sorted(acc))
            return
        for tail in combinations(rest[1:],b-1):
            block=(rest[0],)+tail
            yield from blocks(tuple(i for i in rest if i not in block),
                              acc+[tuple(sorted(palette[i] for i in block))])
    return len(set(blocks(tuple(range(n)),[])))

if __name__=='__main__':
    direct=burn=0
    for n in range(1,11):
        for m in range(n+1,min(n+5,13)):
            for h in range(n*m//2+1):
                a=partitions(n,m,h); z=partitions(m,n,h)
                assert a <= z and (a,z)==(burnside(n,m,h),burnside(m,n,h))
                burn+=1
                if n*m<=12:
                    assert (a,z)==(brute(n,m,h),brute(m,n,h))
                    direct+=1
    print('Two independent integer recurrences agree in',burn,'comparisons.')
    print('Directly enumerated every labeled block partition in',direct,'of those comparisons.')
    for n,m,h in ((5,6,15),(8,9,36),(10,11,43),(12,13,78),(14,15,105),(16,17,136)):
        a,z=partitions(n,m,h),partitions(m,n,h)
        assert (a,z)==(burnside(n,m,h),burnside(m,n,h))
        print(f'n={n} m={m} doubled={h}: {a} <= {z}')

