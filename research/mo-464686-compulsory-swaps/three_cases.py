"""Independent reference encoder and executed witnesses for the paired swap reduction."""
from itertools import permutations, product
import sys
from collections import Counter

def delimit(bits):
    return ''.join('1'+b for b in bits)+'0'

def index(v):
    return delimit(bin(v)[:1:-1] if v else '')

def encode(target,moves):
    return delimit(''.join(index(x) for x in target))+''.join(index(x)+index(y) for x,y in moves)

def swap_inplace(labels,pair):
    a,b=pair
    labels[a],labels[b]=labels[b],labels[a]

def source_outcomes(n,moves):
    reach={tuple(range(n)):()}
    for e in moves:
        results=dict(reach)
        reach={k:v+(False,) for k,v in results.items()}
        for k,v in results.items():
            next_state=list(k)
            swap_inplace(next_state,e)
            reach.setdefault(tuple(next_state),v+(True,))
    return reach

def sparse(edges):
    pairs={frozenset(e) for e in edges}
    return (all(len(p)==2 for p in pairs) and len(pairs)==len(edges)
            and max(Counter(x for e in edges for x in e).values(),default=0)<=3)

def doubled(n,moves,target,selected=None):
    m=len(moves)
    width=2*n
    gates=list(moves)+[(a+n,b+n) for a,b in moves]
    levels=len(gates)+1
    offset=levels*width+2*len(gates)
    count=offset+len(gates)*width
    output=list(range(count))
    raw=[]
    schedule=[]
    def cell(k,j):return k*width+j
    def aux(k,side):return levels*width+2*k+side
    def mid(k,j):return offset+cell(k,j)
    for k,(a,b) in enumerate(gates):
        first=[(cell(k,j),mid(k,j)) for j in range(width)]
        second=[(mid(k,j),cell(k+1,j)) for j in range(width)]
        switch=(mid(k,a),mid(k,b))
        bridges=[(cell(k,a),aux(k,0)),(cell(k,b),aux(k,1))]
        raw.extend([switch]+first+second+bridges)
        if selected is not None:
            schedule.extend((first+[switch] if selected[k%m] else [switch]+first)+second+bridges)
        for j in range(width):
            output[cell(k,j)]=aux(k,0) if j==a else aux(k,1) if j==b else mid(k,j)
            output[mid(k,j)]=cell(k+1,j)
        opposite=(k+m)%(2*m)
        output[aux(opposite,0)]=mid(k,a)
        output[aux(opposite,1)]=mid(k,b)
    output[(levels-1)*width:levels*width]=list(target)+[j+n for j in target]
    for k in range(m):
        a,b=aux(k,0),aux(k,1)
        c,d=aux(m+k,0),aux(m+k,1)
        straight=[(d,a),(b,c),(c,d),(a,b)]
        cross=[(c,d),(d,a),(b,c),(a,b)]
        raw.extend(straight)
        if selected is not None:
            schedule.extend(straight if selected[k] else cross)
    assert sparse(raw)
    assert sorted(output)==list(range(count))
    assert len(raw)==8*m*n+10*m and count==8*m*n+2*n+4*m
    if selected is not None:
        assert Counter(schedule)==Counter(raw)
        state=list(range(count))
        for e in schedule:swap_inplace(state,e)
        assert state==output
    return encode(output,raw)

def cases():
    tested={}
    for n in range(5):
        pairs=[(i,j) for i in range(n) for j in range(i+1,n)]
        families=[()]
        families += [(e,) for e in pairs]
        families += list(product(pairs[:3],repeat=2))
        if n>=2:
            families.extend([tuple((pairs*3)[:3]),tuple((pairs[::-1]*2)[:4]),tuple((b,a) for a,b in pairs[:3])])
        for moves in dict.fromkeys(families):
            solutions=source_outcomes(n,moves)
            for t in permutations(range(n)):
                yes=t in solutions
                tested[encode(t,moves)]=(int(yes),doubled(n,moves,t,solutions.get(t)))
    bad={'','1','11','110','1011','10',delimit('10'),delimit(index(0))+index(0)}
    bad.update(encode(t,ps) for t,ps in [([0,0],[]),([1],[]),([0],[(0,0)]),([0,1],[(1,2)]),([2,1],[(0,1)]),([] ,[(0,1)])])
    for x in bad-set(tested): tested[x]=(-1,'')
    return tested

def extra():
    sets=[(0,[]),(1,[(0,0)]),(2,[(0,1),(1,0)]),(2,[(0,1)]*2),
          (4,[(0,i) for i in range(1,4)]),(6,[(0,i) for i in range(1,5)]),(6,[(i,0) for i in range(1,6)]),
          (4,[(i,j) for i in range(4) for j in range(i)]),(5,[(i,j) for i in range(5) for j in range(i)]),
          (6,[(i,j) for i in range(6) for j in range(i)])]
    for k in range(4):
        sets += [(3,list(es)) for es in product(product(range(3),repeat=2),repeat=k)]
    tests={}
    for n,ps in sets:
        labels=list(range(n))
        for e in ps:swap_inplace(labels,e)
        c=''.join(index(i)+index(j) for i,j in reversed(ps))
        tests[encode(labels,ps),c]=int(sparse(ps))
    return tests

if __name__=='__main__':
    cases1=cases()
    tests=extra()
    if '--vectors' in sys.argv:
        for x,(y,z) in sorted(cases1.items()):print(f'W,{x},{y},{z}')
        for (w,v),y in sorted(tests.items()):print(f'V,{w},{v},{y}')
    else:
        count=Counter(y for y,_ in cases1.values())
        bits=sum(len(z) for _,z in cases1.values())
        print(f'Lean matched {count[1]} yes, {count[0]} no and {count[-1]} invalid inputs and {bits} output bits.')
        print(f'Of {len(tests)} valid unrestricted witnesses, the subcubic verifier accepted {sum(tests.values())} and rejected {len(tests)-sum(tests.values())}.')
