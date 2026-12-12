"""Emit test vectors for the Lean verifier, with an independent exact reference.

Usage: python3 -I witness_cases.py > cases.csv
"""
from collections import Counter
from itertools import combinations, permutations, product
from random import Random


def encode(n, edges, paths):
    def bits(items):
        return ''.join('1' if x else '0' for x in items)
    matrix = bits(tuple(sorted((i,j))) in edges for i in range(n) for j in range(n))
    tail = bits(i==v for path in paths for v in path for i in range(n))
    return '1'*n+'0'+matrix+tail


def decode(word):
    n = word.find('0')
    if n < 0 or len(word) < n+1+n*n:
        return None
    matrix, tail = word[n+1:n+1+n*n], word[n+1+n*n:]
    if (n==0 and tail) or (n and len(tail)%(4*n)):
        return None
    if any(matrix[n*i+j] != matrix[n*j+i] or (i==j and matrix[n*i+j]=='1')
           for i in range(n) for j in range(n)):
        return None
    edges = {(i,j) for i,j in combinations(range(n),2) if matrix[n*i+j]=='1'}
    labels = []
    if n:
        for start in range(0,len(tail),n):
            label = tail[start:start+n]
            if label.count('1')!=1:
                return None
            labels.append(label.index('1'))
    return n, edges, [tuple(labels[i:i+4]) for i in range(0,len(labels),4)]


def edge_part(path):
    return frozenset(tuple(sorted(e)) for e in zip(path,path[1:]))


def evaluate(x,w):
    graph, cert = decode(x), decode(w)
    if graph is None or cert is None or graph[:2]!=cert[:2]:
        return False
    n, edges, prescribed = graph
    if any(sum(i in e for e in edges)!=3 for i in range(n)):
        return False
    # An edge is a bridge precisely when some vertex subset has a singleton cut.
    for mask in range(1,1<<max(0,n-1)):
        if sum(((mask>>i)^(mask>>j))&1 for i,j in edges)==1:
            return False
    paths = cert[2]
    if any(len(set(p))!=4 or not edge_part(p)<=edges for p in prescribed+paths):
        return False
    parts = {edge_part(p) for p in paths}
    if not all(edge_part(p) in parts for p in prescribed):
        return False
    return Counter(e for part in parts for e in part)==Counter(edges)


def partitions(n,edges,limit=10):
    paths = {edge_part(p):p for p in permutations(range(n),4) if edge_part(p)<=edges}
    remaining = limit
    def visit(left, used):
        nonlocal remaining
        if not left:
            remaining -= 1
            yield tuple(used)
            return
        e = min(left)
        for part,p in paths.items():
            if remaining and e in part and part<=left:
                yield from visit(left-part, used+[p])
    yield from visit(edges,[])


def main():
    rng = Random(267038)
    cases = {}
    def test(x,w,want=None):
        verdict = evaluate(x,w)
        if want is not None:
            assert verdict == want
        cases[x,w] = verdict
    empty = encode(0,set(),[])
    test(empty,empty,True)
    words = [''.join(b) for l in range(5) for b in product('01',repeat=l)]
    for x,w in product(words,repeat=2):
        test(x,w)
    complete = set(combinations(range(4),2))
    bipartite = set(product(range(3),range(3,6)))
    cube = {(i,i^(1<<k)) for i in range(8) for k in range(3) if i < i^(1<<k)}
    both = complete | {(u+4,v+4) for u,v in complete}
    half = (complete-{(0,1)}) | {(0,4),(1,4)}
    bridged = half | {(u+5,v+5) for u,v in half} | {(4,9)}
    for n,edges,free in [(4,complete,True),(6,bipartite,True),(8,cube,True),
                         (8,both,True),(10,bridged,False)]:
        sols = list(partitions(n,edges))
        assert sols
        blank = encode(n,edges,[])
        for chosen in sols:
            full = encode(n,edges,chosen)
            p = chosen[0]
            opposite = tuple(reversed(p))
            test(blank,full,free)
            assert len(full)==n+1+3*n*n
            if free:
                repeated=encode(n,edges,[*chosen,chosen[0]])
                test(blank,repeated,True)
                assert len(repeated)==len(full)+4*n
            test(full,full,free)
            test(encode(n,edges,[opposite,p]),encode(n,edges,[opposite,*chosen,p]),free)
            test(encode(n,edges,[p]),encode(n,edges,chosen[1:]),False)
            test(blank,encode(n,edges,[(0,0,0,0),*chosen]),False)
            test(encode(n,edges,[(0,0,0,0)]),full,False)
            test(encode(n,edges-{min(edges)},[]),full,False)
            for _ in range(3):
                pos = rng.randrange(len(full))
                changed = full[:pos]+('1' if full[pos]=='0' else '0')+full[pos+1:]
                test(blank,changed)
                test(changed,full)
            test(blank,full+'0',False)
            test(blank,full[:-1],False)
            # A competing valid path against a fixed full partition.
            alien = next(q for q in permutations(range(n),4) if edge_part(q)<=edges and
                         edge_part(q) not in {edge_part(i) for i in chosen})
            test(encode(n,edges,[alien]),full,False)
    for (x,w),verdict in cases.items():
        print(f'{int(verdict)},{x},{w}')


if __name__ == '__main__':
    main()
