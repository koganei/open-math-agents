"""Independent enumeration of private switches and two-color witnesses."""
from itertools import combinations,permutations,product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from three_cases import encode,index,delimit,doubled,sparse,source_outcomes,swap_inplace

def extensions():
    for n in range(5):
        base=list(combinations(range(n),2))
        families=[()]+[(e,) for e in base]+list(product(base[:3],repeat=2))
        if n>=2:
            families.extend([tuple((base*3)[:3]),tuple((base[::-1]*2)[:4]),tuple((b,a) for a,b in base[:3])])
        for moves in dict.fromkeys(families):
            lifted=[edge for k,(x,y) in enumerate(moves,n) for edge in [(x,k),(y,k),(x,k)]]
            pp=source_outcomes(n,moves)
            big=n+len(moves)
            qq=source_outcomes(big,lifted)
            for t in permutations(range(n)):
                u=t+tuple(range(n,big))
                assert (t in pp)==(u in qq)
                full=doubled(big,lifted,u,qq.get(u))
                yield encode(t,moves),encode(u,lifted),full,t in pp

def witnesses():
    examples=[(0,()),(1,((0,0),)),(2,((0,1),(1,0))),(2,((0,1),)*2),
              (5,tuple((0,i) for i in range(1,5))),(6,tuple((i,j) for i in range(3) for j in range(3,6)))]
    for n in (2,3,4):
        edges=list(combinations(range(n),2))
        for bits in product((0,1),repeat=len(edges)):
            examples.append((n,tuple(e for e,b in zip(edges,bits) if b)))
    tests={}
    for n,ps in examples:
        t=list(range(n))
        for p in ps:swap_inplace(t,p)
        w=encode(t,ps)
        swaps=''.join(index(a)+index(b) for a,b in reversed(ps))
        for coloring in product('01',repeat=n):
            cert=delimit(swaps)+''.join(coloring)
            tests[w,cert]=int(sparse(ps) and all(coloring[a]!=coloring[b] for a,b in ps))
        if ps:
            tests[w,delimit('')+'0'*n]=0
        tests['1'+w+'1','']=0
    return tests

if __name__=='__main__':
    table=list(extensions())
    tests=witnesses()
    if '--vectors' in sys.argv:
        for w,l,f,_ in table: print(f'W,{w},{l},{f}')
        for (w,c),yes in sorted(tests.items()): print(f'C,{w},{c},{yes}')
    else:
        n=sum(y for _,_,_,y in table)
        print(f'Python exhausted the optional choices in both encodings for {n} yes and {len(table)-n} no instances.')
        print(f'Lean matched {len(table)} private-switch outputs and {sum(len(f) for _,_,f,_ in table)} final bits.')
        print(f'Lean matched {sum(tests.values())} accepting and {len(tests)-sum(tests.values())} rejecting two-color witness tests.')
