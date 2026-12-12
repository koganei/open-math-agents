"""Construct a schedule for simple swap graphs of maximum degree two.
The target lists the token in each final slot. Return None exactly on rejection.
Run directly to compare every permutation against every order of small components.
"""
from itertools import permutations


def local(path, closed, dest):
    n = len(path)
    idx = {v:i for i,v in enumerate(path)}
    if not all(dest[v] in idx for v in path):
        return None
    if n == 1:
        return []
    p = [idx[dest[v]] for v in path]
    if closed:
        chosen = set()
        j = 0
        while j not in chosen:
            chosen.add(j)
            j = p[j]
        if len(chosen) == n:
            return None

        def follows(subset):
            return all(p[i] == subset[(k+1) % len(subset)] for k,i in enumerate(subset))

        for flip in (False, True):
            right = [(i in chosen) != flip for i in range(n)]
            if (follows([i for i in range(n) if right[i]]) and
                    follows([i for i in reversed(range(n)) if not right[i]])):
                break
        else:
            return None
    else:
        right = [i < j for i,j in enumerate(p)]
        order = [i for i in range(n) if right[i]]
        order.extend(i for i in reversed(range(n)) if not right[i])
        if not right[0] or any(p[i] != order[(k+1) % n] for k,i in enumerate(order)):
            return None
    # Each interior vertex imposes a comparison of its two incident edges.
    count = n if closed else n-1
    edges = [(path[i],path[(i+1) % n]) for i in range(count)]
    later = [[] for _ in edges]
    degree = [0]*count
    for i in (range(n) if closed else range(1,n-1)):
        a,b = i,(i-1) % count
        if not right[i]:
            a,b = b,a
        later[a].append(b)
        degree[b] += 1
    ready = [i for i,d in enumerate(degree) if d == 0]
    answer = []
    while ready:
        i = ready.pop()
        answer.append(edges[i])
        for j in later[i]:
            degree[j] -= 1
            if not degree[j]:
                ready.append(j)
    assert len(answer) == count
    return answer


def solve(target, edges):
    n = len(target)
    dest = [None]*n
    for slot,t in enumerate(target):
        if not 0 <= t < n or dest[t] is not None:
            return None
        dest[t] = slot
    adj = [[] for _ in target]
    for a,b in edges:
        if not 0 <= a < n or not 0 <= b < n or a == b or b in adj[a]:
            return None
        adj[a].append(b)
        adj[b].append(a)
        if len(adj[a]) > 2 or len(adj[b]) > 2:
            return None
    seen = [False]*n
    answer = []
    for closed in (False,True):
        for start in range(n):
            if seen[start] or (len(adj[start]) == 2) != closed:
                continue
            walk = []
            v = start
            while v is not None:
                seen[v] = True
                walk.append(v)
                v = next((u for u in adj[v] if not seen[u]), None)
            part = local(walk,closed,dest)
            if part is None:
                return None
            answer.extend(part)
    return answer


def play(n, edges):
    a = list(range(n))
    for x,y in edges:
        a[x],a[y] = a[y],a[x]
    return tuple(a)


def test(n, edges):
    possible = {play(n,s) for s in permutations(edges)}
    def canonical(moves):
        return sorted(tuple(sorted(edge)) for edge in moves)
    total = 0
    for p in permutations(range(n)):
        s = solve(p,edges)
        assert (s is not None) == (p in possible), (p,s)
        if s is not None:
            assert canonical(s) == canonical(edges) and play(n,s) == p
        total += 1
    return total,len(possible)


if __name__ == "__main__":
    cases = [test(0,[])]
    for n in range(1,9):
        edges = [(i,i+1) for i in range(n-1)]
        cases.append(test(n,edges))
        if n >= 3:
            cases.append(test(n,edges+[(n-1,0)]))
    cases.append(test(8,[(0,3),(7,3),(7,0),(5,2),(2,4),(6,4)]))
    for p,m in [((0,0),[]), ((2,1),[]), ((0,),[(0,0)]), ((0,),[(0,1)]),
                ((0,1),[(0,1),(1,0)]), ((1,0,3,2),[(0,1),(0,2),(0,3)])]:
        assert solve(p,m) is None
    print(f"{len(cases)} graphs, {sum(n for n,_ in cases)} target permutations.")
    print(f"Constructed and replayed {sum(k for _,k in cases)} schedules. All decisions matched exhaustive enumeration.")
