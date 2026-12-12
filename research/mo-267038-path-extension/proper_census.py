"""Audit all locally proper partial 3-edge-colorings of K3,3 against full Latin squares."""
from collections import Counter
from itertools import permutations,product,combinations
from pathlib import Path
import importlib.util

here=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('verify',here/'verify.py')
v=importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)

perms=list(permutations(range(3)))
edges=list(product(range(3),repeat=2))
full=[tuple(a+b+c) for a,b,c in product(perms,repeat=3) if all(len({a[j],b[j],c[j]})==3 for j in range(3))]


def subwords(word):
    for mask in range(1<<9):
        yield tuple(c if mask>>i&1 else -1 for i,c in enumerate(word))


def proper(x):
    for i in range(3):
        for group in (x[3*i:3*i+3], x[i::3]):
            given=[c for c in group if c!=-1]
            if len(set(given))!=len(given):
                return False
    return True


def orbit(x):
    for rows,cols,colors in product(perms,repeat=3):
        a=tuple(-1 if x[3*i+j]==-1 else colors[x[3*i+j]] for i in rows for j in cols)
        yield a
        yield tuple(a[3*j+i] for i,j in edges)


def main():
    assert len(full)==12
    frequency=Counter(w for word in full for w in subwords(word))
    counts=Counter()
    unresolved=set()
    for partial in product((-1,0,1,2),repeat=9):
        if proper(partial):
            m=9-partial.count(-1)
            counts[m,bool(frequency[partial])]+=1
            if not frequency[partial]:
                unresolved.add(partial)
    critical={a for a in unresolved if all(frequency[a[:i]+(-1,)+a[i+1:]] for i in range(9) if a[i]!=-1)}
    todo=critical.copy()
    print('marks   extendible   locally proper but impossible')
    for m in range(10):
        print(f'{m:5d} {counts[m,True]:12d} {counts[m,False]:30d}')
    print(f'{sum(counts.values())} locally proper partial colorings; {len(unresolved)} impossible; {len(critical)} inclusion-minimal impossible.')
    index=0
    while todo:
        rep=min(todo,key=lambda a:(9-a.count(-1),a))
        equivalence=set(orbit(rep))
        assert equivalence<=critical
        todo-=equivalence
        marked={e:k for e,k in zip(edges,rep) if k!=-1}
        target=v.graft.reduce_precoloring(3,edges,marked)
        adj,paths=v.from_bits(target.bits())
        assert v.cover_count(adj,paths)==0
        for omit in marked:
            reduced={e:k for e,k in marked.items() if e!=omit}
            target=v.graft.reduce_precoloring(3,edges,reduced)
            adj,paths=v.from_bits(target.bits())
            actual=v.cover_count(adj,paths)
            assert actual==v.source_count(3,set(edges),reduced) and actual>0
        index+=1
        entries=' '.join(f'{i}{j}={c}' for (i,j),c in marked.items())
        print(f'class {index}, orbit {len(equivalence)}: {entries}')
    print(f'Direct target exact cover rejected all {index} representatives and accepted every immediate one-mark deletion.')


if __name__=='__main__':
    main()
