import sys, itertools
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from lpform import tau
def allind(nv, edges):
    adj = {v: set() for v in range(nv)}
    for a, b in edges: adj[a].add(b); adj[b].add(a)
    out = []
    for m in range(1 << nv):
        S = [v for v in range(nv) if (m >> v) & 1]
        if any(b in adj[a] for a in S for b in S): continue
        out.append(m)
    return out
def lp(nv, edges, cols_all):
    A, B = len(edges), len(cols_all)
    nw = A * B
    cons = []
    for v in range(nv):
        Ev = [i for i, e in enumerate(edges) if v in e]
        cols = [j for j, m in enumerate(cols_all) if not (m >> v) & 1]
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
    return -res.fun
G11 = [(0,9),(0,10),(1,4),(1,8),(2,5),(2,10),(3,6),(3,7),(4,8),(4,10),(5,8),(5,9),(6,7),(6,10),(7,9),(8,9)]
tests = {'triangle': (3, [(0,1),(0,2),(1,2)]), 'C5': (5, [(i,(i+1)%5) for i in range(5)]), 'G11': (11, G11)}
for name, (nv, ed) in tests.items():
    cols = allind(nv, ed)
    print(name, 'E+tau', len(ed) + tau(nv, ed), 'cols', len(cols), 'LP', round(lp(nv, ed, cols), 4), flush=True)
