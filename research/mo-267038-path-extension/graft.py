"""Replace each precolored edge by a six-vertex bipartite graph and one prescribed P4.

Vertices 0..n-1 are on the left, and n..2*n-1 are on the right.  Input
edges use separate zero-based labels on each side.  Colors are 0, 1, 2.
"""
import argparse
import json
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Instance:
    side: int
    edges: frozenset
    paths: tuple

    def bits(self):
        """The exact unary-header, matrix, one-hot path encoding in MO 267038."""
        vertices = 2*self.side
        adjacency = {(u, self.side+v) for u,v in self.edges}
        adjacency |= {(v,u) for u,v in adjacency}
        out = bytearray([1]*vertices + [0])
        out.extend((u,v) in adjacency for u in range(vertices) for v in range(vertices))
        for path in self.paths:
            for u in path:
                out.extend(v==u for v in range(vertices))
        return bytes(out)


def reduce_precoloring(side, edges, marked):
    edges = frozenset(edges)
    if side < 0 or any(not 0<=u<side or not 0<=v<side for u,v in edges):
        raise ValueError("edge vertex out of bounds")
    left = [0]*side
    right = [0]*side
    for u,v in edges:
        left[u] += 1
        right[v] += 1
    if any(d!=3 for d in left+right):
        raise ValueError("input must be cubic and bipartite")
    if not marked.keys()<=edges or any(k not in (0,1,2) for k in marked.values()):
        raise ValueError("the precoloring must assign edge colors from 0, 1, 2")
    result = set(edges.difference(marked))
    enlarged = side+3*len(marked)
    paths = []
    for pos,((u,v),c) in enumerate(sorted(marked.items())):
        offset = side+3*pos
        result.update(((u,offset),(offset,v)))
        result.update((offset+i,offset+j) for i in range(3) for j in range(3) if (i,j)!=(0,0))
        paths.append((enlarged+offset+c,offset+(c+1)%3,enlarged+offset+(c+2)%3,offset+c))
    return Instance(enlarged,frozenset(result),tuple(paths))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("input",type=Path,help="JSON with side, edges [[u,v],...], and marked [[u,v,c],...]")
    p.add_argument("--bits",action="store_true",help="emit the project encoding as ASCII 0/1")
    args = p.parse_args()
    src = json.loads(args.input.read_text())
    marked = {}
    for u,v,c in src["marked"]:
        if (u,v) in marked and marked[u,v]!=c:
            p.error("the same edge was given conflicting colors")
        marked[u,v]=c
    out = reduce_precoloring(src["side"],map(tuple,src["edges"]),marked)
    if args.bits:
        print("".join(map(str,out.bits())))
    else:
        print(json.dumps(dict(side=out.side,edges=sorted(out.edges),paths=out.paths)))


if __name__ == "__main__":
    main()

