"""Compute A365642 and check the prefix tests using exact integer arithmetic."""
from math import gcd, prod
from collections import Counter
from heapq import heappop, heappush
from itertools import combinations
from pathlib import Path
from sympy import factorint
import sys

class Queue:
    """All numbers with one exact prime support, generated in order."""
    def __init__(self, primes):
        self.primes = primes
        self.heap = [(prod(primes),0)]

    def take(self):
        val, first = heappop(self.heap)
        for j in range(first,len(self.primes)):
            heappush(self.heap,(val*self.primes[j],j))
        return val

def walk(n):
    reference = [int(r.split()[1]) for r in Path("b365642.txt.hist").read_text().splitlines() if r.strip()]
    seq = [1,2]
    primes = [False,True]
    front = {(2,):Queue((2,))}
    front[(2,)].take()
    used = set(seq)
    records = []
    largest=2
    for index in range(3,n+1):
        s = seq[-1]+seq[-2]
        ps=tuple(sorted(factorint(s)))
        lo = None
        for size in range(1,len(ps)+1):
            for sub in combinations(ps,size):
                if lo is not None and prod(sub)>=lo:
                    continue
                if sub not in front:
                    front[sub] = Queue(sub)
                val = front[sub].heap[0][0]
                if lo is None or val<lo:
                    lo, support = val,sub
        x=front[support].take()
        assert x==lo and x not in used and gcd(x,seq[-1])==1 and gcd(x,seq[-2])==1
        if x>largest:
            assert all(p in used or p==x for p in ps)
            largest=x
            records.append((index,x,s))
        used.add(x)
        primes.append(len(support)==1 and support[0]==x)
        seq.append(x)
        if index<=len(reference):
            assert x==reference[index-1]
    assert seq[:len(reference)]==reference
    turns=[(j+1,seq[j],seq[j+1]) for j in range(n-1) if primes[j]]
    print("published",len(reference),"terms",n,"prime turns",len(turns),"records after 2",len(records))
    print("last record (index, entry, sum)",records[-1])
    for m in range(2,22):
        if 2*m**2>len(turns):break
        counts = Counter(-x*pow(q,-1,m)%m for j,q,x in turns[:2*m**2] if gcd(q,m)==1)
        least,r = min((counts[r],r) for r in range(m))
        if least<m:
            print("First failure with 2m^2 prime terms (modulus, residue, count)",m,r,least)
            break
    print("modulus  last index  least count  count for r=1")
    for m in range(2,n+1):
        if m**3>len(turns):break
        counts=Counter()
        for j,q,x in turns[:m**3]:
            if gcd(q,m)==1:
                counts[-x*pow(q,-1,m)%m]+=1
            else:assert gcd(q,x)==1
        least=min(counts[r] for r in range(m))
        assert least>=m
        print(m,turns[m**3-1][0],least,counts[1])
    print("All residue tests passed through",m-1)

if __name__ == "__main__":
    walk(int(sys.argv[1]) if len(sys.argv)>1 else 1000000)

