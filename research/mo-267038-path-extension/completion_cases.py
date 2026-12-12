"""Compare both sides of cubic completion with an independent edge-coloring search."""
import itertools
import random
import sys
from collections import Counter

ABSENT, FREE = -2, -1
BITS = {ABSENT:'000',FREE:'100',0:'101',1:'110',2:'111'}

def doubled(m,n,edges):
    out=dict(edges)
    out.update({(m+j,n+i):c for (i,j),c in edges.items()})
    rows=Counter(i for i,j in edges)
    cols=Counter(j for i,j in edges)
    out.update({(i,n+i):FREE for i in range(m) if rows[i]<3})
    out.update({(m+j,j):FREE for j in range(n) if cols[j]<3})
    return m+n,m+n,out

def complete(m,n,edges):
    for _ in range(3):
        m,n,edges=doubled(m,n,edges)
    assert all(sum(i==a for i,j in edges)==3 for a in range(m))
    assert all(sum(j==b for i,j in edges)==3 for b in range(n))
    return m,edges

def colorable(m,n,edges):
    used_rows=[0]*m
    used_cols=[0]*n
    free=[]
    for (i,j),c in edges.items():
        if c==FREE:
            free.append((i,j))
            continue
        bit=1<<c
        if (used_rows[i]|used_cols[j])&bit: return False
        used_rows[i]|=bit
        used_cols[j]|=bit
    def visit(at):
        if at==len(free): return True
        best=at
        mask=8
        score=4
        for k in range(at,len(free)):
            i,j=free[k]
            available=7&~(used_rows[i]|used_cols[j])
            count=available.bit_count()
            if count<score:
                mask,best,score=available,k,count
                if score==0: return False
                if score==1: break
        free[best],free[at]=free[at],free[best]
        i,j=free[at]
        while mask:
            bit=mask&-mask
            mask^=bit
            used_rows[i]|=bit
            used_cols[j]|=bit
            if visit(at+1): return True
            used_rows[i]^=bit
            used_cols[j]^=bit
        free[best],free[at]=free[at],free[best]
        return False
    return visit(0)

def raw(m,n,edges):
    return ''.join(BITS[edges.get((i,j),ABSENT)] for i in range(m) for j in range(n))

def edge_table(m,n,values):
    return {(i,j):v for (i,j),v in zip(itertools.product(range(m),range(n)),values,strict=True) if v!=ABSENT}

def vectors():
    rng=random.Random(267038)
    for m,n in [(0,0),(0,3),(3,0),(1,1),(1,3),(3,1),(2,2),(2,3),(3,2),(3,3),(4,3)]:
        cases=[tuple([ABSENT]*(m*n)),tuple([FREE]*(m*n))]
        for _ in range(12):
            cases.append(tuple(rng.choice(tuple(BITS)) for _ in range(m*n)))
        for v in dict.fromkeys(cases):
            edges=edge_table(m,n,v)
            if max(Counter(i for i,j in edges).values(),default=0)>3 or max(Counter(j for i,j in edges).values(),default=0)>3:
                continue
            k,out=complete(m,n,edges)
            print(m,n,raw(m,n,edges),'1'*k+'0'+raw(k,k,out),sep=',')

def exhaustive():
    counts=Counter()
    for values in itertools.product(tuple(BITS),repeat=6):
        edges=edge_table(2,3,values)
        k,out=complete(2,3,edges)
        a,b=colorable(2,3,edges),colorable(k,k,out)
        assert a==b,values
        counts[a]+=1
    print(f"All {sum(counts.values())} rectangular 2-by-3 partial precolorings matched after cubic completion: {counts[True]} extendible and {counts[False]} nonextendible.")

if __name__=='__main__':
    if sys.argv[1:]==['--vectors']: vectors()
    else: exhaustive()
