# Root test of the "multiplicity-aware class rule":
# does the KW grid (edges x maximal independent sets) admit a structure with R parts in J+1 layers?
#   parts: monochromatic rectangles (rows subset of E(v), columns = MIS avoiding v), each with a layer in 0..J
#   every cell covered; two parts of the same layer are disjoint;
#   layer i >= 1: (rows used by layer i) x (columns used by layer i) is covered by P(x_y), y = vertices owning a part of layer 1..i
# A circuit with s gates over these inputs gives such a structure with R + J <= s + 1  (Lemma A', see NOTES).
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc

def graph(nv, edges):
    adj = {v: set() for v in range(nv)}
    for a, b in edges: adj[a].add(b); adj[b].add(a)
    mis = []
    for m in range(1 << nv):
        S = [v for v in range(nv) if (m >> v) & 1]
        if any(b in adj[a] for a in S for b in S): continue
        if all((m >> v) & 1 or any(u in adj[v] for u in S) for v in range(nv)): mis.append(m)
    return mis

def solve(nv, edges, R, J, extra_cols=None, verbose=False):
    mis = graph(nv, edges) if extra_cols is None else extra_cols
    A, B = len(edges), len(mis)
    cnt = [0]
    def nv_():
        cnt[0] += 1; return cnt[0]
    cl = []
    t = [[nv_() for v in range(nv)] for r in range(R)]
    rho = [[nv_() for e in range(A)] for r in range(R)]
    gam = [[nv_() for m in range(B)] for r in range(R)]
    lam = [[nv_() for l in range(J + 1)] for r in range(R)]
    c = [[[nv_() for m in range(B)] for e in range(A)] for r in range(R)]
    for r in range(R):
        cl.append(t[r][:])
        for v, w in itertools.combinations(range(nv), 2): cl.append([-t[r][v], -t[r][w]])
        cl.append(lam[r][:])
        for a, b in itertools.combinations(range(J + 1), 2): cl.append([-lam[r][a], -lam[r][b]])
        for e, (u, v) in enumerate(edges):
            cl.append([-rho[r][e], t[r][u], t[r][v]])
        for m in range(B):
            for v in range(nv):
                if (mis[m] >> v) & 1: cl.append([-gam[r][m], -t[r][v]])
        for e in range(A):
            for m in range(B):
                x = c[r][e][m]
                cl.append([-x, rho[r][e]]); cl.append([-x, gam[r][m]]); cl.append([x, -rho[r][e], -gam[r][m]])
        if r + 1 < R:   # symmetry: types nondecreasing
            for v in range(nv):
                cl.append([-t[r][v]] + [t[r + 1][w] for w in range(v, nv)])
    for e in range(A):
        for m in range(B):
            cl.append([c[r][e][m] for r in range(R)])
            for r1, r2 in itertools.combinations(range(R), 2):
                for l in range(J + 1):
                    cl.append([-c[r1][e][m], -c[r2][e][m], -lam[r1][l], -lam[r2][l]])
    for i in range(1, J + 1):
        rowU = [nv_() for e in range(A)]; colU = [nv_() for m in range(B)]; Y = [nv_() for v in range(nv)]
        for r in range(R):
            for e in range(A): cl.append([-rho[r][e], -lam[r][i], rowU[e]])
            for m in range(B): cl.append([-gam[r][m], -lam[r][i], colU[m]])
        for v in range(nv):
            aux = []
            for r in range(R):
                a = nv_(); aux.append(a)
                cl.append([-a, t[r][v]]); cl.append([-a] + [lam[r][l] for l in range(1, i + 1)])
            cl.append([-Y[v]] + aux)
        for e, (u, v) in enumerate(edges):
            for m in range(B):
                cl.append([-rowU[e], -colU[m]] + [Y[w] for w in (u, v) if not (mis[m] >> w) & 1])
    s = Cadical153(bootstrap_with=cl)
    t0 = time.time()
    ok = s.solve()
    res = None
    if ok:
        mod = set(x for x in s.get_model() if x > 0)
        res = []
        for r in range(R):
            v = [v for v in range(nv) if t[r][v] in mod][0]
            l = [l for l in range(J + 1) if lam[r][l] in mod][0]
            rows = [edges[e] for e in range(A) if rho[r][e] in mod]
            cols = [m for m in range(B) if gam[r][m] in mod]
            if rows and cols: res.append((l, v, rows, len(cols)))
    return ok, time.time() - t0, res

G11 = [(0,9),(0,10),(1,4),(1,8),(2,5),(2,10),(3,6),(3,7),(4,8),(4,10),(5,8),(5,9),(6,7),(6,10),(7,9),(8,9)]
GR = {'triangle': (3, [(0,1),(0,2),(1,2)]), 'P4': (4, [(0,1),(1,2),(2,3)]), 'C5': (5, [(i,(i+1)%5) for i in range(5)]),
      'C4': (4, [(0,1),(1,2),(2,3),(3,0)]), 'bull': (5, [(0,1),(0,2),(1,2),(1,3),(2,4)]),
      'tri+tri': (5, [(0,1),(0,2),(1,2),(2,3),(2,4),(3,4)]), 'G11': (11, G11)}
if __name__ == '__main__':
    name = sys.argv[1]; total = int(sys.argv[2])     # total = R + J  (= s + 1)
    nv, ed = GR[name]
    Js = [int(x) for x in sys.argv[3].split(',')] if len(sys.argv) > 3 else range(0, 4)
    for J in Js:
        R = total - J
        ok, dt, res = solve(nv, ed, R, J)
        print(name, 'R+J=%d' % total, 'J=%d' % J, 'R=%d' % R, 'SAT' if ok else 'UNSAT', '%.1fs' % dt, flush=True)
        if ok and len(sys.argv) > 4:
            for x in sorted(res): print('   layer %d  x%d  rows %s  ncols %d' % x)
