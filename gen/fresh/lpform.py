# Fractional rectangle-partition (Karchmer-Wigderson) bound for the edge function of a graph:
#   max sum w(e,m)  s.t.  for every vertex v, nonempty S subset E(v):  sum_{m not containing v} max(0, sum_{e in S} w(e,m)) <= 1
# = LP dual of "partition the grid edges x maximal independent sets into monochromatic rectangles".
# Formula leaf count >= ceil(value); formula gate count >= ceil(value) - 1.
import sys, itertools
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

def graph(nv, edges):
    adj = {v: set() for v in range(nv)}
    for a, b in edges: adj[a].add(b); adj[b].add(a)
    mis = []
    for m in range(1 << nv):
        S = [v for v in range(nv) if (m >> v) & 1]
        if any(b in adj[a] for a in S for b in S): continue
        if all((m >> v) & 1 or any(u in adj[v] for u in S) for v in range(nv)): mis.append(m)
    return adj, mis

def lp(nv, edges, verbose=False):
    adj, mis = graph(nv, edges)
    A, B = len(edges), len(mis)
    nw = A * B
    cons = []  # (v, S(list of edge idx), cols)
    for v in range(nv):
        Ev = [i for i, e in enumerate(edges) if v in e]
        cols = [j for j, m in enumerate(mis) if not (m >> v) & 1]
        for r in range(1, len(Ev) + 1):
            for S in itertools.combinations(Ev, r):
                cons.append((v, S, cols))
    nz = sum(len(c[2]) for c in cons)
    nvar = nw + nz
    rows = nz + len(cons)
    M = lil_matrix((rows, nvar)); rhs = np.zeros(rows)
    zi = nw; r = 0
    for (v, S, cols) in cons:
        z0 = zi
        for j in cols:
            for e in S: M[r, e * B + j] = 1
            M[r, zi] = -1; r += 1; zi += 1
        for q in range(z0, zi): M[r, q] = 1
        rhs[r] = 1; r += 1
    c = np.zeros(nvar); c[:nw] = -1
    bounds = [(None, None)] * nw + [(0, None)] * nz
    res = linprog(c, A_ub=M.tocsr(), b_ub=rhs, bounds=bounds, method='highs')
    return -res.fun, res.x[:nw].reshape(A, B), mis

def tau(nv, edges):
    best = nv
    for m in range(1 << nv):
        if all((m >> a) & 1 or (m >> b) & 1 for a, b in edges): best = min(best, bin(m).count('1'))
    return best

if __name__ == '__main__':
    G11 = [(0,9),(0,10),(1,4),(1,8),(2,5),(2,10),(3,6),(3,7),(4,8),(4,10),(5,8),(5,9),(6,7),(6,10),(7,9),(8,9)]
    tests = {'triangle': (3, [(0,1),(0,2),(1,2)]), 'P4': (4, [(0,1),(1,2),(2,3)]), 'C5': (5, [(i,(i+1)%5) for i in range(5)]),
             'C4': (4, [(0,1),(1,2),(2,3),(3,0)]), 'G11': (11, G11)}
    for v in range(4):
        tests['G11-%d' % v] = (11, [e for e in G11 if v not in e])
    for name, (nv, ed) in tests.items():
        used = sorted(set(x for e in ed for x in e)); mp = {x: i for i, x in enumerate(used)}
        ed2 = [(mp[a], mp[b]) for a, b in ed]
        val, w, mis = lp(len(used), ed2)
        print(name, 'E', len(ed2), 'tau', tau(len(used), ed2), 'E+tau', len(ed2) + tau(len(used), ed2), 'LP', round(val, 4), 'rows', len(ed2), 'x', len(mis))
