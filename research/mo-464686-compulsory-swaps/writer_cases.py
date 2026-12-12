"""Independent raw-word decoder and costed-writer comparison vectors."""
from itertools import product
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from independent_cases import encode, doubled

def frame(word):
    n=0
    while 2*n<len(word) and word[2*n]=='1':
        n+=1
    return ''.join(word[2*i+1:2*i+2] or '0' for i in range(n)),word[2*n+1:]

def fields(word):
    values=[]
    while word:
        value,word=frame(word)
        values.append(value)
    return values

def binaries(n):
    return {format(i,'b')[::-1] if i else '':i for i in range(n)}

def output(word):
    a,b=frame(word)
    target=fields(a)
    decode=binaries(len(target))
    t=[decode.get(v,0) for v in target]
    raw=[decode.get(v,0) for v in fields(b)]
    moves=list(zip(raw[::2],raw[1::2]))
    n,m=len(t),len(moves)
    width,k=2*n,2*m
    gates=moves+[(n+a,n+b) for a,b in moves]
    pos=lambda i,j:width*i+j
    port=lambda i,b:pos(k+1,0)+2*i+b
    target_out=[port(i,0) if j==a else port(i,1) if j==b else pos(i+1,j)
                for i,(a,b) in enumerate(gates) for j in range(width)]
    target_out+=t+[n+j for j in t]+[pos(i+1,j) for i,p in enumerate(gates) for j in p]
    edges=[]
    for i,(a,b) in enumerate(gates):
        edges.extend((pos(i,j),pos(i+1,j)) for j in range(width))
        edges.extend([(pos(i,a),pos(i,b)),(pos(i,a),port(i,0)),(pos(i,b),port(i,1))])
    for i in range(m):
        x=port(i,0)
        for y in [port(i+m,0),port(i,1),port(i+m,1)]:edges.extend([(x,y)]*2)
    return encode(target_out,edges)

if __name__=='__main__':
    words={''.join(q) for j in range(8) for q in product('01',repeat=j)}
    for t,ps in [([],[]),([0],[]),([0,1],[]),([1,0],[(0,1)]),([1,0],[(1,0)]),
                 ([0,1],[(0,1),(0,1)]),([2,0,1],[(1,2),(0,1)])]:
        w=encode(t,ps)
        assert output(w)==doubled(len(t),ps,tuple(t))
        words.add(w)
    if '--vectors' in sys.argv:
        for w in sorted(words): print(w+','+output(w))
    else:
        print(f'{len(words)} raw inputs and {sum(len(output(w)) for w in words)} output bits for the bounded binary writer.')

