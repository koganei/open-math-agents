"""Independent reference implementation for table -> optional -> compulsory switches."""
from itertools import permutations, product
from pathlib import Path
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from independent_cases import encode, doubled

def table_word(n,edges,pins):
    codes=('101','110','111')
    return '1'*n+'0'+''.join('000' if x not in edges else codes[pins[x]] if x in pins else '100'
                             for x in range(n*n))

def optional(n,edges,pins):
    rows=[sorted(x for x in edges if x//n==a) for a in range(n)]
    cols=[sorted(x for x in edges if x%n==b) for b in range(n)]
    assert all(len(r)==3 for r in rows+cols)
    choices=[[z for z in permutations(row) if all(pins.get(x,c)==c for c,x in enumerate(z))] for row in rows]
    # A conflict inside a left triple is compiled to the fixed two-wire rejection.
    if not all(choices):
        return [1,0],[],None
    # Exhaust every allowed left assignment until a right-proper one is found.
    solution=None
    for partial in product(*choices):
        colors={x:c for z in partial for c,x in enumerate(z)}
        if all(len({colors[x] for x in col})==3 for col in cols):
            solution=partial
            break
    seed=[z[0] for z in choices]
    slots=range(n*n)
    dest={x:c for col in cols for c,x in enumerate(col)}
    target=[seed[x%n][dest[x]] if x in edges else x for x in slots]
    assert sorted(target)==list(slots)
    left=[x//n if x in edges and x not in pins else n+x for x in slots]
    right=[x%n if x in edges else n+x for x in slots]
    last=[dest.get(x,2) for x in slots]
    moves=[]
    selected=[]
    current=list(slots)
    def apply_band(keys,desired):
        for i in slots:
            j=current.index(desired[i])
            assert keys[i]==keys[j] and (j>=i or i==j)
            for k in slots:
                if k!=i and keys[k]==keys[i]:
                    moves.append((i,k))
                    selected.append(k==j)
                    if k==j:
                        current[i],current[k]=current[k],current[i]
        assert current==desired
    if solution is not None:
        first=list(slots)
        for a,row in enumerate(solution):
            for c,x in enumerate(row):
                first[x]=seed[a][c]
        apply_band(left,first)
        second=list(slots)
        for col in cols:
            for x in col:
                second[col[colors[x]]]=first[x]
        apply_band(right,second)
        apply_band(last,target)
    else:
        for keys in [left,right,last]:
            moves.extend((i,j) for i in slots for j in slots if i!=j and keys[i]==keys[j])
    return target,moves,selected if solution is not None else None

def corpus():
    yield 0,set(),{}
    rng=Random(464686)
    for n in [3,4,5]:
        edges={a*n+((a+b)%n) for a in range(n) for b in range(3)}
        yield n,edges,{}
        yield n,edges,{0:0,1:0}
        yield n,edges,{0:2,(n-1)*n:2}
        yield n,edges,{x:((x%n)-(x//n))%n for x in edges}
        for _ in range(9):
            pins={x:rng.randrange(3) for x in rng.sample(sorted(edges),rng.randrange(2,2*n+1))}
            yield n,edges,pins
    # Locally legal on both sides, yet no extension exists.
    yield 3,set(range(9)),{0:0,1:1,5:2}

def run():
    seen=set()
    yes=no=bits=matched=compulsory=0
    for n,edges,pins in corpus():
        word=table_word(n,edges,pins)
        if word in seen:
            continue
        seen.add(word)
        target,moves,selected=optional(n,edges,pins)
        assert all(0<=a<len(target) and 0<=b<len(target) and a!=b for a,b in moves)
        result=encode(target,moves)
        if selected is not None:
            yes+=1
            compulsory+=len(doubled(n*n,moves,target,selected))
        else:
            no+=1
            if moves:
                matched+=1
        bits+=len(result)
        if '--vectors' in sys.argv:
            print(word+','+result)
    if '--vectors' not in sys.argv:
        print(f'{yes} feasible and {no} infeasible cubic tables, including {matched} rejections with valid row seeds.')
        print(f'{len(seen)} table inputs, {bits} optional-switch output bits, {compulsory} compulsory output bits with complete verified schedules.')
if __name__=='__main__':
    run()
