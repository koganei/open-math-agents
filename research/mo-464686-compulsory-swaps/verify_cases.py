"""Check certificate acceptance against permutation enumeration and raw-word decoding."""
from collections import Counter
from itertools import permutations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from independent_cases import encode, index
from writer_cases import frame,fields,binaries

def pack(pairs):
    return ''.join(index(i)+index(j) for i,j in pairs)
def execute(n,order):
    row=list(range(n))
    for a,b in order:row[a],row[b]=row[b],row[a]
    return tuple(row)
def oracle(w,c):
    a,b=frame(w)
    raw,src=fields(a),fields(b)
    n,m=len(raw),len(src)//2
    lookup=binaries(n)
    target=[lookup.get(k,0) for k in raw]
    def pairs(bits):
        ls=[lookup.get(k,0) for k in bits]+[0]*(2*m)
        return list(zip(ls[:2*m:2],ls[1:2*m:2]))
    known,back=pairs(src),pairs(fields(c))
    return (w==encode(target,known) and all(i<n and j<n for i,j in known+back)
            and Counter(known)==Counter(back) and execute(n,reversed(back))==tuple(target))

tests={}
for n in range(4):
    cycle=[(i,(i+1)%n) for i in range(n)]
    families=[(),tuple(cycle),tuple(reversed(cycle))]
    if cycle:families.extend([(cycle[0],cycle[0]),(cycle[0],(cycle[0][1],cycle[0][0])),((0,0),)])
    for moves in dict.fromkeys(families):
        orders=set(permutations(moves))
        outcomes={execute(n,p) for p in orders}
        for t in permutations(range(n)):
            w=encode(t,moves)
            exact=[(pack(p[::-1]),execute(n,p)==t) for p in orders]
            assert any(v for _,v in exact)==(t in outcomes)
            for c,v in exact:
                assert oracle(w,c)==v
                tests[w,c]=v
            for c in ['', '0','10', pack([(0,0)]*len(moves))]:
                tests[w,c]=oracle(w,c)
for w in ['', '1','11','100','10001',encode([0,0],[]),encode([2],[]),encode([],[(1,1)]),encode([0],[(0,1)])]:
    for c in ['', '100', pack([(0,0)])]:
        tests[w,c]=oracle(w,c)
if '--vectors' in sys.argv:
    for (w,c),ok in sorted(tests.items()):print(w+','+c+','+str(int(ok)))
else:
    good=sum(tests.values())
    print(f'Lean matched {good} accepted and {len(tests)-good} rejected input/certificate pairs.')

