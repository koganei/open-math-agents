"""Independent reference encoder and executed witnesses for the paired swap reduction."""
from itertools import permutations, product
import argparse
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

def doubled(n,moves,target,selected=None):
    m=len(moves)
    width=2*n
    gates=list(moves)+[(a+n,b+n) for a,b in moves]
    levels=len(gates)+1
    count=levels*width+2*len(gates)
    output=list(range(count))
    raw=[]
    schedule=[]
    def cell(k,j):return k*width+j
    def aux(k,side):return levels*width+2*k+side
    for k,(a,b) in enumerate(gates):
        links=[(cell(k,j),cell(k+1,j)) for j in range(width)]
        switch=(cell(k,a),cell(k,b))
        bridges=[(cell(k,a),aux(k,0)),(cell(k,b),aux(k,1))]
        raw.extend(links+[switch]+bridges)
        if selected is not None:
            schedule.extend(([switch]+links if selected[k%m] else links+[switch])+bridges)
        for j in range(width):
            output[cell(k,j)]=aux(k,0) if j==a else aux(k,1) if j==b else cell(k+1,j)
        output[aux(k,0)]=cell(k+1,a)
        output[aux(k,1)]=cell(k+1,b)
    output[(levels-1)*width:levels*width]=list(target)+[j+n for j in target]
    for k in range(m):
        a,b=aux(k,0),aux(k,1)
        c,d=aux(m+k,0),aux(m+k,1)
        e,f,g=(a,c),(a,b),(a,d)
        raw.extend([e,e,f,f,g,g])
        if selected is not None:
            schedule.extend([e,e,f,f,g,g] if selected[k] else [e,f,g,e,f,g])
    assert sorted(output)==list(range(count))
    assert len(raw)==2*m*(width+3)+6*m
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

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--vectors',action='store_true')
    arg=p.parse_args()
    db=cases()
    if arg.vectors:
        for x,(y,z) in db.items():print(f'{x},{y},{z}')
    else:
        count=Counter(y for y,_ in db.values())
        bits=sum(len(z) for _,z in db.values())
        print(f'{count[1]} reachable and {count[0]} unreachable fixed-order source instances, {count[-1]} malformed or illegal words, {bits} independently serialized output bits.')
        print(f'All {count[1]} selected compulsory schedules used the exact swap multiset and produced the fixed target.')
