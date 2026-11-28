# Root test of the "shared-formula structure" (multiplicity-aware class rule, DAG form):
#   classes 0..J; Pi_0 = grid, Pi_i (i >= 1) a rectangle; parts = monochromatic rectangles (type v: rows in E(v),
#   columns = zero-rows avoiding v) each assigned to one class and lying inside its Pi; same class => disjoint;
#   child relation ch(i) (children of i >= 1 have smaller index; every class >= 1 has a parent);
#   tiling: Pi_i is covered by the parts of class i and the Pi_j of its children;
#   units: class i >= 1 has (#parts + #children) >= 2.
# Claim (Lemma A'): a circuit with s gates gives such a structure with  #parts + J <= s + 1.
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from layer import graph, GR

def solve(nv, edges, R, J, units=True, proof=None):
    mis = graph(nv, edges)
    A, B = len(edges), len(mis)
    cnt = [0]
    def nw():
        cnt[0] += 1; return cnt[0]
    cl = []
    t = [[nw() for v in range(nv)] for r in range(R)]
    rho = [[nw() for e in range(A)] for r in range(R)]
    gam = [[nw() for m in range(B)] for r in range(R)]
    lam = [[nw() for l in range(J + 1)] for r in range(R)]
    c = [[[nw() for m in range(B)] for e in range(A)] for r in range(R)]
    PR = [None] + [[nw() for e in range(A)] for i in range(1, J + 1)]
    PC = [None] + [[nw() for m in range(B)] for i in range(1, J + 1)]
    ch = {}
    for i in range(0, J + 1):
        for j in range(1, J + 1):
            if i == 0 or j < i: ch[i, j] = nw()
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
        if r + 1 < R:
            for v in range(nv):
                cl.append([-t[r][v]] + [t[r + 1][w] for w in range(v, nv)])
        for i in range(1, J + 1):
            for e in range(A): cl.append([-rho[r][e], -lam[r][i], PR[i][e]])
            for m in range(B): cl.append([-gam[r][m], -lam[r][i], PC[i][m]])
    for e in range(A):
        for m in range(B):
            for r1, r2 in itertools.combinations(range(R), 2):
                for l in range(J + 1):
                    cl.append([-c[r1][e][m], -c[r2][e][m], -lam[r1][l], -lam[r2][l]])
            for i in range(0, J + 1):
                lits = []
                for r in range(R):
                    d = nw(); cl.append([-d, c[r][e][m]]); cl.append([-d, lam[r][i]]); lits.append(d)
                for j in range(1, J + 1):
                    if (i, j) in ch:
                        q = nw(); cl.append([-q, ch[i, j]]); cl.append([-q, PR[j][e]]); cl.append([-q, PC[j][m]]); lits.append(q)
                if i == 0: cl.append(lits)
                else: cl.append([-PR[i][e], -PC[i][m]] + lits)
    for j in range(1, J + 1):
        cl.append([ch[i, j] for i in range(0, J + 1) if (i, j) in ch])
        if units:
            lits = [lam[r][j] for r in range(R)] + [ch[j, k] for k in range(1, j)]
            if len(lits) < 2:
                cl.append([]); continue
            enc = CardEnc.atleast(lits=lits, bound=2, top_id=cnt[0], encoding=EncType.seqcounter)
            cnt[0] = max(cnt[0], enc.nv)
            cl.extend(enc.clauses)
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
            res.append((l, v, rows, len(cols)))
        res.append(('children', sorted(k for k in ch if ch[k] in mod)))
    return ok, time.time() - t0, res, (cnt[0], len(cl))

if __name__ == '__main__':
    name = sys.argv[1]; total = int(sys.argv[2])
    nv, ed = GR[name]
    Js = [int(x) for x in sys.argv[3].split(',')]
    for J in Js:
        R = total - J
        ok, dt, res, sz = solve(nv, ed, R, J)
        print(name, 'parts+J=%d' % total, 'J=%d' % J, 'parts=%d' % R, 'SAT' if ok else 'UNSAT', '%.1fs' % dt, 'vars/clauses', sz, flush=True)
        if ok and len(sys.argv) > 4:
            for x in res: print('   ', x)
