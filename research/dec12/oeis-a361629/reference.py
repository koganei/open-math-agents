"""Compare both C++ traces with a direct set simulation and the OEIS table."""
from pathlib import Path
from math import prod
import sys
def factors(n):
    d=2
    s=set()
    while d*d<=n:
        while n%d==0:
            n//=d
            s.add(d)
        d+=1
    if n>1: s.add(n)
    return s
def trace(length,product):
    a=[1,2]
    used=set(a)
    while len(a)<length:
        x,y=map(factors,a[-2:])
        p=(prod(x) if product else max(x)) if x==y else max(x^y)
        z=p
        while z in used:z+=p
        a.append(z)
        used.add(z)
    return a
published=[int(s.split()[1]) for s in Path(sys.argv[1]).read_text().splitlines() if s.strip() and not s.startswith('#')]
assert len(published)==16384
runs=Path(sys.argv[2]).read_text().split('rule ')[1:]
assert len(runs)==2
for product,run in enumerate(runs):
    a=trace(len(published),product)
    assert [f'{i} {x}' for i,x in enumerate(a,1)]==[s for s in run.splitlines() if s[:1].isdigit()]
    bad=[i for i,(x,y) in enumerate(zip(a,published),1) if x!=y]
    print(run.split()[0],len(bad),'differences',bad[:1],'at 87 to 89',a[86:89])
    if product:assert not bad
    else:assert bad[0]==89 and len(bad)==16285
