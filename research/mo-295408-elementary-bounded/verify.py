"""Exact finite checks for the sampling argument, independent of the Lean implementation."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import comb, factorial, prod

def denom(w):return prod(factorial(t) for t in Counter(w).values())
def arr(s):return factorial(sum(s))//prod(map(factorial,s))
def weight(s,w):
    used=Counter(w)
    r=tuple(n-used[i] for i,n in enumerate(s))
    return Q(arr(r),arr(s)) if min(r,default=0)>=0 else Q(0)

@cache
def chunks(s,fs,excess):
    if not fs:return Q(1)
    t=fs[0]
    total=Q(0)
    for counts in product(*(range(min(t,v)+1) for v in s)):
        if sum(counts)!=t:continue
        v=tuple(n-c for n,c in zip(s,counts))
        den=prod(map(factorial,counts))
        total+=Q(arr(v)*factorial(t),den*arr(s))*(den-int(excess))*chunks(v,fs[1:],excess)
    return total

def profiles(n,cap=5,least=1):
    if not n:yield ()
    for f in range(least,min(n,cap)+1):
        for r in profiles(n-f,cap,f):yield (f,)+r

def main():
    word_checks=groups=pool_count=0
    for k in range(1,5):
        for s in combinations(range(1,8),k):
            for f in range(1,min(4,sum(s))+1):
                words=list(product(range(k),repeat=f))
                masses=[weight(s,w) for w in words]
                assert sum(masses)==1
                pairs=[sum(a==b for a,b in combinations(w,2)) for w in words]
                if sum(s)>1:
                    q=Q(sum(a*(a-1) for a in s),sum(s)*(sum(s)-1))
                    assert sum(p*h for p,h in zip(masses,pairs))==comb(f,2)*q
                    assert q>=(1-Q(k,sum(s)))/k
                assert sum(denom(w) for w in words)==prod(k+j for j in range(f))
                assert all(denom(w)>=1+c for w,c in zip(words,pairs))
                assert chunks(s,(f,),True)==sum(p*(denom(w)-1) for p,w in zip(masses,words))
                word_checks+=len(words);groups+=1
            pool_count+=1
    cases=0
    for k,b in [(2,3),(3,2),(3,3),(3,4),(4,3),(4,4)]:
        for fs in profiles(k*b):
            if max(fs)<3:continue
            pool=(b,)*k
            expand=sum(chunks(pool,tuple(fs[i] for i in sub),True)
                       for r in range(len(fs)+1) for sub in combinations(range(len(fs)),r))
            original=chunks(pool,fs,False)
            assert expand==original
            cases+=1
    print(f'{pool_count} distinct row pools, {groups} one-color distributions, {word_checks} individual words.')
    print(f'Full marked-color expansion agreed in all {cases} rectangle profiles.')
    example=chunks((4,)*3,(3,)*4,False)
    print(f'Four tripled colors, three rows of four: normalized labeled matrix count J = {example}.')

if __name__=='__main__':main()

