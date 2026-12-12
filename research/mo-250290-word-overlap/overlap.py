"""Companion algorithms for MO 250290. Python 3.11+, standard library only.

Each rule and each word is a tuple of zero-based letters. 'None' excludes an
overlap only within the declared scope of that test. No heuristic cutoffs.
"""
from collections import defaultdict, deque
from itertools import chain, product


def valid(r):
    if len(r) < 2 or any(x < 0 or x >= len(r) for w in r for x in w):
        raise ValueError("bad alphabet or rule")


def expand(rows, w):
    return tuple(chain.from_iterable(rows[a] for a in w))


def powers(r, n):
    rows = tuple((a,) for a in range(len(r)))
    for _ in range(n):
        rows = tuple(expand(rows, w) for w in r)
    return rows


def caps(r, rows, side, cap):
    """First exponent realizing each possible truncated edge of the coded word."""
    clip = (lambda w: w[:cap]) if side == 0 else (lambda w: w[-cap:])
    assert cap > 0
    rows = tuple(map(clip, rows))
    seen, ends = set(), {}
    while rows not in seen:
        ends.setdefault(rows[side], len(seen))
        seen.add(rows)
        rows = tuple(clip(expand(rows, w)) for w in r)
    return ends


def window(f, g, x, y, q):
    """Overlap of q whole blocks plus a positive cut. Also works at cut zero."""
    return (all((x[i], y[-1-q+i]) in f for i in range(q+1)) and
            all((y[-q+i], x[i]) in g for i in range(q)))


def scalar(r, s, p, b):
    """Complete decision given period certificate. Return (m, k, length) or None."""
    valid(r)
    if min(s, p, b) < 1:
        raise ValueError("s, p and b must be positive")
    out = powers(r, s)
    step = powers(r, p)
    slots = tuple(tuple((a, i) for i in range(len(w))) for a, w in enumerate(out))
    children = {}
    for a, w in enumerate(step):
        row = expand(slots, w)
        if len(row) != b*len(out[a]):
            raise ValueError("length ratio fails")
        for i, t in enumerate(slots[a]):
            children[t] = row[b*i:b*(i+1)]
    # One exponent may be smaller than s. Any such witness fits this cap.
    cap = max(len(w) for j in range(s) for w in powers(r, j)[:2])
    left, right = (caps(r, powers(r, 0), i, cap) for i in range(2))
    for (x, m), (y, k) in product(left.items(), right.items()):
        for l in range(1, min(len(x), len(y))+1):
            if x[:l] == y[-l:]:
                return m, k, l
    if not children:
        return None
    # After removing as many common p-step layers as possible, at least
    # one exponent has a remainder in 0,...,p-1. Keeping that many slots
    # on the other side is enough. We can safely allow two larger depths.
    cap = max(len(w) for j in range(s, s+p) for w in powers(r, j)[:2])
    if cap == 0:
        return None
    left, right = (caps(r, slots, i, cap) for i in range(2))
    pairs = frozenset(product(children, repeat=2))
    f = frozenset(((a,i), (c,j)) for (a,i), (c,j) in pairs if out[a][i] == out[c][j])
    # The second cut has length 0 in the initial state.
    todo = deque([(f, pairs, 0, 1, 1)])
    seen = set()
    while todo:
        f, g, n, width, d = todo.popleft()
        if (f,g) in seen:
            continue
        seen.add((f,g))
        for (x, m), (y, k) in product(left.items(), right.items()):
            for q in range(min(len(x), len(y))):
                if window(f, g, x, y, q):
                    return s+n*p+m, s+n*p+k, q*width+d
        for q in range(b):
            ff = frozenset((x,y) for x,y in pairs if window(f,g,children[x],children[y],q))
            gg = frozenset((x,y) for x,y in pairs if window(g,f,children[x],children[y],b-1-q))
            if (ff,gg) not in seen:
                todo.append((ff, gg, n+1, b*width, q*width+d))
    return None


def bounded_letters(r):
    """A live letter is growing iff it can reach a cycle from which a
    branching live letter can be reached. Mortal letters are bounded.
    """
    valid(r)
    n = len(r)
    live = set(range(n))
    for _ in r:
        live = {i for i,w in enumerate(r) if any(a in live for a in w)}
    graph = {i: [a for a in r[i] if a in live] for i in live}
    reach = {i: set(vs) for i,vs in graph.items()}
    for a in sorted(live):
        for v in reach.values():
            if a in v:
                v.update(reach[a])
    branch = {i for i in live if len(graph[i]) > 1}
    rich = {i for i in live if i in reach[i] and reach[i] & branch}
    return set(range(n)) - {i for i in live if reach[i] & rich}


def prefix_graph(r, a, fixed):
    """All prefixes of the maximal bounded-letter prefixes, as an epsilon NFA.
    Sources are arbitrary depths. Every vertex is final, even mid-edge.
    """
    rows = tuple((i,) if i in fixed else () for i in range(len(r)))
    orbit, num, edges = [], {}, []
    while rows not in num:
        num[rows] = len(orbit)
        orbit.append(rows)
        rows = tuple(expand(rows, w) if i in fixed else () for i,w in enumerate(r))
    for j in range(len(orbit)):
        # A depth decreases by 1. The target can be anywhere on the
        # tail or cycle provided that one forward step gives the source.
        edges.append((j+1 if j+1 < len(orbit) else num[rows], j))
    adj = defaultdict(list)
    vertices = set()
    def add(x, y, w):
        vertices.update([x,y])
        for j, c in enumerate(w):
            z = y if j+1 == len(w) else len(vertices)
            vertices.add(z)
            adj[x].append((c,z))
            x = z
        if not w:
            adj[x].append((None,y))
    if a in fixed:
        starts = {'start'}
        for words in orbit:
            add('start', 'end', words[a])
    else:
        starts = {(a,j) for j in range(len(orbit))}
        for c, w in enumerate(r):
            if c in fixed:
                continue
            k = next(i for i,v in enumerate(w) if v not in fixed)
            assert all(d in fixed for d in w[:k])
            for i,j in edges:
                add((c,i), (w[k],j), expand(orbit[j],w[:k]))
    return starts, vertices, adj


def quiet(r):
    """Return (m,k,length) for an all-bounded overlap, else None."""
    fixed = bounded_letters(r)
    if not fixed:
        return None
    left, _, adj = prefix_graph(r, 0, fixed)
    rev = tuple(w[::-1] for w in r)
    goal, right, rev_edges = prefix_graph(rev, 1, fixed)
    back = defaultdict(list)
    for i, xs in rev_edges.items():
        for c,j in xs:
            back[j].append((c,i))
    todo = deque((i,j,()) for i,j in product(left,right))
    seen = set()
    while todo:
        i,j,w = todo.popleft()
        state = i,j,bool(w)
        if state in seen:
            continue
        seen.add(state)
        if w and j in goal:
            a,b = (caps(r,powers(r,0),s,len(w)) for s in range(2))
            assert all(c in fixed for c in w)
            return a[w], b[w], len(w)
        for c,i2 in adj[i]:
            if c is None:
                todo.append((i2,j,w))
            else:
                for d,j2 in back[j]:
                    if c == d:
                        todo.append((i2,j2,w+(c,)))
        for d,j2 in back[j]:
            if d is None:
                todo.append((i,j2,w))
    return None
