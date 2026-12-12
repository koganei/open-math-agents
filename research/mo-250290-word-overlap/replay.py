"""Small exhaustive comparisons. Run with assertions enabled."""
from itertools import product
from collections import Counter
from overlap import scalar, quiet, bounded_letters
import sys

if not __debug__:
    raise RuntimeError("assertions are required")


def expand(r, w):
    return tuple(t for x in w for t in r[x])


def replay(r, answer, bounded=None):
    if answer is None:
        return False
    m,k,l = answer
    x,y = (0,),(1,)
    for _ in range(m):
        x = expand(r,x)
    for _ in range(k):
        y = expand(r,y)
    assert 0<l<=min(len(x), len(y)) and x[:l] == y[-l:], (r,answer,x,y)
    if bounded is not None:
        assert all(a in bounded for a in x[:l])
    return True


def brute(r, depth):
    x,y = (0,),(1,)
    left, right = set(), set()
    for i in range(depth+1):
        left.update(x[:j] for j in range(1,len(x)+1))
        right.update(y[-j:] for j in range(1,len(y)+1))
        x,y = expand(r,x),expand(r,y)
    return left & right


def independent_fixed(r):
    # Survivors at N, then the number of survivors in generation j.
    # Each strict rise in that number is a walk of length j to a branching
    # vertex. If one such walk has length at least N, it contains a cycle.
    n = len(r)
    v = [1]*n
    for _ in r:
        v = [sum(v[x] for x in w) for w in r]
    v = [int(x>0) for x in v]
    for _ in r:
        v = [sum(v[x] for x in w) for w in r]
    old = v
    for _ in r:
        v = [sum(v[x] for x in w) for w in r]
    return {i for i in range(n) if old[i]==v[i]}


def certificates(r):
    v = [1]*len(r)
    hist = [v]
    for _ in range(5):
        v = [sum(v[x] for x in w) for w in r]
        hist.append(v)
    for s,p in ((1,1),(1,2),(2,1),(2,2),(1,3),(3,1),(3,2)):
        a,b = hist[s],hist[s+p]
        t = max(b)//max(a) if max(a) else 1
        if t>0 and [t*u for u in a]==b:
            return s,p,t
    return None


def compare(n,width,only,depth):
    words = [w for i in range(width if only else 0,width+1)
             for w in product(range(n),repeat=i)]
    stats=Counter()
    for r in product(words,repeat=n):
        stats["rules"] += 1
        matches=brute(r,depth)
        fixed=independent_fixed(r)
        assert fixed==bounded_letters(r)
        cert=certificates(r)
        if cert:
            stats["scaling"] += 1
            ans=scalar(r,*cert)
            yes=replay(r,ans)
            assert yes or not matches,(r,cert,ans,matches)
            stats["yes"] += yes
            stats["deeper"] += yes and not matches
            if yes and ans[2]>1:
                stats["long"] += 1
        ans=quiet(r)
        qyes=replay(r,ans,fixed)
        qm=any(set(w)<=fixed for w in matches)
        assert qyes or not qm,(r,ans,matches,fixed)
        stats["quiet"]+=qyes
        stats["quiet_deeper"]+=qyes and not qm
    print(n,width,"uniform" if only else "at most",depth,dict(sorted(stats.items())))


if __name__ == "__main__":
    period = ((4,4,1),(3,2),(),(4,4,1),(0,))
    assert scalar(period,2,2,3) == (1,2,3)
    assert quiet(period) is None
    quiet_only = ((5,2,3,4,0,0),(1,1,2,3,4),(2,),(3,),(4,),())
    assert quiet(quiet_only)==(2,1,3)
    assert certificates(quiet_only) is None
    compare(2,2,True,6)
    compare(2,3,True,5)
    compare(3,2,True,6)
    compare(2,3,False,5)
    compare(3,2,False,6)
    if "--extended" in sys.argv:
        compare(4,2,False,5)

