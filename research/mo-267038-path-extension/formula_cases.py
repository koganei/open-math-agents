"""Independent graph construction and colorability search on signed NAE-3SAT formulas."""
from itertools import product
from pathlib import Path
from random import Random
import runpy
import sys

completion = runpy.run_path(str(Path(__file__).with_name('completion_cases.py')))
sandbox = runpy.run_path(str(Path(__file__).with_name('gadget_cases.py')))
FREE = -1


def graph(v, clauses):
    m = len(clauses)
    width = 3*m+1
    size = 4*width*v
    edges = {}
    def vnode(i, tag, slot):
        return (4*i+'rgab'.index(tag))*width+slot
    for i in range(v):
        ring = sandbox['ring']([FREE]*width, [FREE]*width)
        for ((row_tag, row_slot), (col_tag, col_slot)), val in ring.items():
            edges[vnode(i,row_tag,row_slot),vnode(i,col_tag,col_slot)] = val
    for c, clause in enumerate(clauses):
        for (r, j), val in sandbox['clause']([0]*3).items():
            if j >= 6:
                continue
            if 1 <= r <= 3:
                index, positive = clause[r-1]
                vertex = vnode(index, 'a' if positive else 'b', 3*c+r-1)
            else:
                vertex = size+9*c+r
            key = vertex, size+6*c+j
            assert key not in edges
            edges[key] = val
    return size+9*m, size+6*m, edges


def formulas():
    yield 0, ()
    yield 3, ()
    clauses = tuple(product(((0,False),(0,True)), repeat=3))
    for m in [0,1,2]:
        for cs in product(clauses, repeat=m):
            yield 1, cs
    rng = Random(358006)
    for v,m in [(2,1),(2,2),(3,2),(2,3),(3,3)]:
        for _ in range(8):
            yield v,tuple(tuple((rng.randrange(v),bool(rng.randrange(2))) for _ in range(3)) for _ in range(m))


def run(vectors):
    total = yes = 0
    for v,cs in formulas():
        m,n,edges = graph(v,cs)
        if vectors:
            literal_string = ' '.join(str(2*i+int(sign)) for c in cs for i,sign in c)
            cells = completion['raw'](m,n,edges)
            print(v,len(cs),literal_string,cells,sep=',')
        else:
            possible = any(all(len({assignment[i] == sign for i,sign in c})>1 for c in cs)
                           for assignment in product([False,True],repeat=v))
            result = completion['colorable'](m,n,edges)
            assert result == possible, (v,cs)
            yes += possible
            total += 1
    if not vectors:
        print(f'{total} signed formulas matched independent bipartite edge-coloring search: {yes} satisfiable, {total-yes} unsatisfiable.')


if __name__ == '__main__':
    run(sys.argv[1:]==['--vectors'])
