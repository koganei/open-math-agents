"""Check the planar cube substitution with independent P4 exact cover and graph serialization."""
from itertools import product
from pathlib import Path
import runpy
import sys

root = Path(__file__).resolve().parent
reference = runpy.run_path(str(root/'reduction_cases.py'))
verify = reference['verify']
Instance = verify.graft.Instance
# Entry k lists right-end, left-center, right-center, left-end, in that order.
paths = ((3,1,0,2), (3,1,2,0), (3,0,2,1))


def transform(n, edges, precolor):
    marks = sorted(precolor)
    side = n + 4 * len(marks)
    board = set(edges) - set(marks)
    demands = []
    for i, (u, v) in enumerate(marks):
        start = n + 4 * i
        board.add((u,start+1))
        board.add((start,v))
        board.update((start+a,start+b) for a,b in product(range(4),repeat=2)
                     if a!=b and (a,b)!=(0,1))
        d,a,b,c = paths[precolor[u,v]]
        demands.append((side+start+d,start+a,side+start+b,start+c))
    return Instance(side,frozenset(board),tuple(demands))


def main():
    tables = [(0,set(),{}), *verify.samples()]
    if sys.argv[1:]==['--vectors']:
        for n,edges,marks in tables:
            bits=transform(n,edges,marks).bits()
            print(reference['word'](n,edges,marks),''.join(map(str,bits)),sep=',')
        return
    count = yes = total = 0
    for n,edges,marks in tables:
        instance=transform(n,edges,marks)
        adjacency,prescribed=verify.from_bits(instance.bits())
        source=verify.source_count(n,edges,marks)
        target=verify.cover_count(adjacency,prescribed)
        assert source==target,(n,marks,source,target)
        assert len({v for p in prescribed for v in p})==4*len(marks)
        yes += source>0
        total += source
        count += 1
    print(f'{count} exact-cover counts matched independent edge precoloring counts ({yes} feasible, {count-yes} infeasible, {total} partitions).')


if __name__=='__main__':
    main()

