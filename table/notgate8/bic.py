"""Monotone witness for OR_{uv in E} x_u x_v via an optimal biclique cover.
cost(A,B) = |A|+|B|-1 gates; k bicliques joined by k-1 ORs."""
import itertools
from functools import lru_cache

def bicliques(E):
    V = sorted(set(v for e in E for v in e))
    adj = {v: set() for v in V}
    for a, b in E: adj[a].add(b); adj[b].add(a)
    eid = {frozenset(e): i for i, e in enumerate(E)}
    out = {}
    for r in range(1, len(V) + 1):
        for A in itertools.combinations(V, r):
            common = set(V)
            for a in A: common &= adj[a]
            common -= set(A)
            # every nonempty subset B of common gives a biclique; keep all (small graphs)
            cl = sorted(common)
            for s in range(1, len(cl) + 1):
                for B in itertools.combinations(cl, s):
                    if min(A) > min(B): continue
                    mask = 0
                    for a in A:
                        for b in B: mask |= 1 << eid[frozenset((a, b))]
                    c = len(A) + len(B) - 1
                    if mask not in out or out[mask][0] > c: out[mask] = (c, A, B)
    return out

def best_cover(E):
    bl = bicliques(E)
    full = (1 << len(E)) - 1
    items = sorted(bl.items(), key=lambda kv: kv[1][0])
    @lru_cache(None)
    def go(rem):
        if rem == 0: return (0, ())
        low = (rem & -rem)
        best = (10**9, ())
        for mask, (c, A, B) in items:
            if not mask & low: continue
            r = go(rem & ~mask)
            if r[0] + c + 1 < best[0]: best = (r[0] + c + 1, r[1] + ((A, B),))
        return best
    c, cov = go(full)
    return c - 1, list(cov)

def circuit(E, n=7):
    """gates list [(op,(a,b))] with wires 0..n-1 inputs; output = last gate."""
    c, cov = best_cover(E)
    gates = []
    def g(op, a, b):
        gates.append((op, (a, b))); return n + len(gates) - 1
    def orall(xs):
        w = xs[0]
        for x in xs[1:]: w = g('or', w, x)
        return w
    terms = []
    for A, B in cov:
        terms.append(g('and', orall(list(A)), orall(list(B))))
    orall(terms)
    assert len(gates) == c
    return c, gates

if __name__ == '__main__':
    E = [(0,3),(0,4),(1,4),(0,5),(1,5),(4,5),(0,6),(2,6),(3,6),(4,6)]
    print(circuit(E))
