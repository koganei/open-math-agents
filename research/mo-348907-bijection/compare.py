"""Exhaust both sides of Sulanke's two-dimensional bijection, keeping the marks."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb
from sys import argv
from functools import lru_cache

# True = X_2, False = X_1. Each word omits the extra terminal X_1.
@lru_cache(None)
def paths(n):
    def visit(w,a,b):
        if b==n:
            yield w
        if a<n:
            yield from visit(w+(True,),a+1,b)
        if b<a:
            yield from visit(w+(False,),a,b+1)
    return tuple(visit((),0,0))

def valley(w):
    return sum(x<y for x,y in zip(w,w[1:]))

def canonical(bits):
    level=low=start=0
    for j,x in enumerate(bits[:-1],1):
        level+=1 if x else -1
        if level<low: low,start=level,j
    assert sum(1 if x else -1 for x in bits)==-1
    return start

def rot(t,j): return t[j:]+t[:j]

def delete(path,marked):
    c=path+(False,)
    assert len(set(marked))==2 and all(not c[i] for i in marked)
    # Each gap is indexed by the surviving letter immediately preceding it.
    keep=tuple(i for i in range(len(c)) if i not in marked)
    bits=tuple(not c[i] for i in keep)
    s=canonical(bits)
    new=rot(bits,s)
    gaps=tuple(sorted((j-s)%len(keep) for j,i in enumerate(keep)
                      for _ in range((keep[(j+1)%len(keep)]-i-1)%len(c))))
    assert len(gaps)==2 and not new[-1]
    return new[:-1],gaps

def insert(path,gaps):
    c=path+(False,)
    large,marks=[],[]
    for j,x in enumerate(c):
        large.append(not x)
        for _ in range(gaps.count(j)):
            marks.append(len(large))
            large.append(False)
    s=canonical(large)
    w=rot(large,s)
    assert not w[-1]
    return tuple(w[:-1]),tuple(sorted((i-s)%len(w) for i in marks))

def verify(n):
    counts=Counter(); seen=set()
    for p in paths(n):
        c=p+(False,)
        for marked in combinations((i for i,x in enumerate(c) if not x),2):
            image=delete(p,marked)
            assert image not in seen
            seen.add(image)
            assert insert(*image)==(p,marked)
    for p in paths(n-1):
        c=p+(False,); L=len(c)
        k0=valley(p)
        special=set(i for i in range(L) if not c[i] and not c[(i+1)%L])
        assert len(special)==n-1-k0
        counts.clear()
        for gaps in combinations_with_replacement(range(L),2):
            h=len(set(gaps)&special); k=k0+h
            lifted=insert(p,gaps)
            assert valley(lifted[0])==k and delete(*lifted)==(p,gaps)
            seen.remove((p,gaps))
            counts[h]+=1
        for h in range(3):
            k=k0+h
            assert counts[h]==comb(len(special),h)*comb(n+k+1-h,2-h)
    assert not seen
    return len(paths(n))*comb(n+1,2)

if __name__=='__main__':
    total=0
    for n in range(2,int(argv[1]) + 1 if len(argv)>1 else 9):
        count=verify(n);total+=count
        print(f'n={n}: {count} marked paths in each direction',flush=True)
    print(f'{total} marked paths verified in each direction')
