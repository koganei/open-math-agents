"""Exact parity-entropy tests on arbitrary binary Hamming landmarks."""
from collections import Counter
from itertools import product
from math import comb
from random import Random

def verify(n, rows):
    d, size=len(rows), 2**n
    hist=Counter(tuple((word ^ row).bit_count() for row in rows) for word in range(size))
    # Hamming distance and agreement profiles have identical collision counts.
    q=sum(c*c for c in hist.values())
    bin_counts=[comb(n,k) for k in range(n+1)]
    left=q**size * size**(d*size)
    right=2**((d-1)*size)*size**(2*size)
    for c in bin_counts: right*=c**(d*c)
    assert left>=right
    for i in range(d):
        marginal=Counter()
        for y,count in hist.items(): marginal[y[i]]+=count
        assert [marginal[k] for k in range(n+1)]==bin_counts
    for y in hist:
        assert len({(t+row.bit_count())%2 for t,row in zip(y,rows)})==1
    return q

if __name__=='__main__':
    count=0
    for n in range(1,5):
        for d in range(1,4):
            for rows in product(range(2**n),repeat=d):
                verify(n,rows);count+=1
    print(f'{count} exhaustive ordered landmark families; all exact integer entropy inequalities hold.')
    rng=Random(208020)
    count=0
    for n in (5,6,7):
        for d in (1,2,3,4,8,12):
            for _ in range(12):
                verify(n,[rng.randrange(2**n) for _ in range(d)]);count+=1
    print(f'{count} reproducible additional landmark families through length 7 and dimension 12.')

