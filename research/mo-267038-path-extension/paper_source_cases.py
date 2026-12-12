"""Independent 3-SAT and monotone NAE truth tables for the PaperLib bridge."""
from itertools import product
from random import Random

def formulas():
    yield 0, ()
    for n in range(1, 4):
        yield n, ()
        for clause in product(range(2*n), repeat=3):
            yield n, (clause,)
    for n in (1, 2):
        # Opposite unit constraints written as repeated 3-literal clauses.
        for k in range(n):
            yield n, ((2*k,)*3, (2*k+1,)*3)
    rng = Random(267038)
    for _ in range(140):
        n, m = rng.randrange(1, 4), rng.randrange(2, 5)
        yield n, tuple(tuple(rng.randrange(2*n) for _ in range(3)) for _ in range(m))

def monotone(n, source):
    triples = [(k,n+k,n+k) for k in range(n)]
    z = 2*n+2*len(source)
    for j, clause in enumerate(source):
        a,b,c = (tag//2 + (0 if tag%2 else n) for tag in clause)
        y = 2*n+j
        opposite = y+len(source)
        triples.extend(((a,b,y),(opposite,c,z),(y,opposite,opposite)))
    return triples

def source_sat(n, clauses):
    for a in product((False,True), repeat=n):
        if all(any(a[t//2] == bool(t%2) for t in clause) for clause in clauses):
            return True
    return False

def target_sat(clauses):
    indices = sorted({t for c in clauses for t in c})
    for a in product((False,True), repeat=len(indices)):
        values = dict(zip(indices,a,strict=True))
        if all(not (values[x] == values[y] == values[z]) for x,y,z in clauses):
            return True
    return False

def word(n, source):
    return ''.join('1'+'1'*v+'0' for c in monotone(n,source) for v in c)

if __name__=='__main__':
    for n, src in formulas():
        yes = source_sat(n,src)
        assert yes == target_sat(monotone(n,src)), (n,src)
        tags = ' '.join(str(tag) for c in src for tag in c)
        print(n,tags,word(n,src),int(yes),sep=',')

