"""Compare the original and transformed solution counts with independent, exhaustive algorithms."""
import importlib.util
import itertools
import random
import sys
from functools import lru_cache
from pathlib import Path

here=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location("graft",here/"graft.py")
graft=importlib.util.module_from_spec(spec)
sys.modules["graft"]=graft
spec.loader.exec_module(graft)


def source_count(n,edges,marked):
    rows=[tuple(sorted(v for u,v in edges if u==i)) for i in range(n)]
    used=[0]*n
    def backtrack(i):
        if i==n:
            return 1
        total=0
        for colors in itertools.permutations(range(3)):
            zipped=list(zip(rows[i],colors))
            if any(used[j] & (1<<k) or marked.get((i,j),k)!=k for j,k in zipped):
                continue
            for j,k in zipped: used[j]^=1<<k
            total+=backtrack(i+1)
            for j,k in zipped: used[j]^=1<<k
        return total
    return backtrack(0)


def from_bits(encoded):
    n=encoded.index(0)
    assert len(encoded)>=n+1+n*n
    bits=encoded[n+1:n+1+n*n]
    adj=[{j for j in range(n) if bits[i*n+j]} for i in range(n)]
    if n==0:
        assert len(encoded)==1
        return [],[]
    assert all(len(adj[i])==3 and i not in adj[i] and all(i in adj[j] for j in adj[i]) for i in range(n))
    tail=encoded[n+1+n*n:]
    assert len(tail)%(4*n)==0
    labels=[]
    for offset in range(0,len(tail),n):
        block=tail[offset:offset+n]
        assert sum(block)==1
        labels.append(block.index(1))
    return adj,[labels[j:j+4] for j in range(0,len(labels),4)]


def cover_count(adj,prescribed):
    pairs=sorted((i,j) for i,row in enumerate(adj) for j in row if i<j)
    bits={e:1<<k for k,e in enumerate(pairs)}
    def triple(path):
        assert len(set(path))==4
        return sum(bits[min(u,v),max(u,v)] for u,v in zip(path,path[1:]))
    triples={triple((a,b,c,d)) for b,c in pairs for a in adj[b]-{c} for d in adj[c]-{b} if a!=d}
    active=(1<<len(pairs))-1
    for t in {triple(path) for path in prescribed}:
        assert t in triples
        if active&t!=t:
            return 0
        active^=t
    incident=[[] for _ in pairs]
    for t in triples:
        y=t
        while y:
            bit=y&-y
            incident[bit.bit_length()-1].append(t)
            y-=bit
    @lru_cache(None)
    def visit(active):
        if not active:
            return 1
        work=active
        best=None
        while work:
            bit=work&-work
            options=[p for p in incident[bit.bit_length()-1] if active&p==p]
            if not options:
                return 0
            if best is None or len(options)<len(best):
                best=options
            if len(best)==1:
                break
            work-=bit
        return sum(visit(active^p) for p in best)
    return visit(active)


def bridges(adj):
    # Direct deletion test for every edge, independent of cubic bipartiteness.
    for i,row in enumerate(adj):
        for j in row:
            if j<=i:continue
            seen={i}
            todo=[i]
            while todo:
                x=todo.pop()
                for y in adj[x]:
                    if x==i and y==j:continue
                    if y not in seen:
                        seen.add(y)
                        todo.append(y)
            if j not in seen:
                return True
    return False


def case(n,edges,marks):
    target=graft.reduce_precoloring(n,edges,marks)
    assert target.side==n+3*len(marks)
    assert len(target.edges)==len(edges)+9*len(marks)
    adj,paths=from_bits(target.bits())
    assert len(paths)==len(marks)
    assert not bridges(adj)
    expected=source_count(n,edges,marks)
    actual=cover_count(adj,paths)
    assert actual==expected,(edges,marks,actual,expected)
    return actual


def samples():
    rnd=random.Random(267038)
    all3={(i,j) for i in range(3) for j in range(3)}
    yield (3,all3,{})
    for e in sorted(all3):
        for c in range(3):yield (3,all3,{e:c})
    for e,f in itertools.combinations(sorted(all3),2):
        for a,b in itertools.product(range(3),repeat=2):yield (3,all3,{e:a,f:b})
    for _ in range(60):
        size=rnd.randrange(3,10)
        mark=rnd.sample(sorted(all3),size)
        yield (3,all3,{e:rnd.randrange(3) for e in mark})
    for perm in itertools.permutations(range(4)):
        edges={(i,j) for i in range(4) for j in range(4) if j!=perm[i]}
        for size in [0,1,2,4,7]:
            mark=rnd.sample(sorted(edges),size)
            yield (4,edges,{e:rnd.randrange(3) for e in mark})
    for n in [5,6]:
        edges={(i,(i+j)%n) for i in range(n) for j in (0,1,3)}
        for size in [0,1,2,4,n,2*n]:
            mark=rnd.sample(sorted(edges),size)
            yield (n,edges,{e:rnd.randrange(3) for e in mark})


def main():
    small=graft.reduce_precoloring(0,[],{})
    assert from_bits(small.bits())==([],[]) and cover_count([],[])==1
    adj = [set(range(4))-{i} for i in range(4)]
    p = (0,1,2,3)
    assert cover_count(adj,[p,p[::-1],p])==cover_count(adj,[p])==1
    tests=positive=negative=multiple=0
    def check(n,edges,marked):
        nonlocal tests,positive,negative,multiple
        num=case(n,edges,marked)
        tests+=1
        positive+=num>0
        negative+=num==0
        multiple+=num>1
    for sample in samples():
        check(*sample)
    all3={(i,j) for i in range(3) for j in range(3)}
    print(f"Parsed the project bit encoding and exhaustively compared {tests} source/target pairs, with {positive} yes and {negative} no.")
    print(f"The entire solution count agreed in every case, including {multiple} instances with more than one solution.")
    print("Every marked edge adds 6 vertices, 9 net edges and one prescribed P4. Direct deletion checks found no bridges.")
    print("K3,3 has 12 colorings/partitions before pinning, 4 with one prescribed edge color, and 0 if adjacent edges have the same fixed color.")
    assert source_count(3,all3,{})==12 and source_count(3,all3,{(0,0):0})==4 and source_count(3,all3,{(0,0):0,(0,1):0})==0


if __name__=="__main__":
    main()

