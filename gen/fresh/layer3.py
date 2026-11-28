# Root test, "system of formulas with shared sub-formulas".
# Soundness: cut the circuit at its J shared gates (non-input gates of fan-out >= 2) into J+1 trees (output + each
# shared gate); every gate lies in exactly one tree; the Karchmer-Wigderson split of P(root) down each tree gives
# one rectangle per leaf (leaf = a use of an input or of a shared gate).  P(w) = {edge rows where w=1} x {zero rows where w=0}.
#   classes 0..J (class 0: Pi_0 = grid; class j >= 1: a rectangle Pi_j = P(shared gate j));
#   tiles of class i: pairwise disjoint rectangles covering Pi_i; a tile is either
#      an input tile (vertex v; inside P(x_v) = E(v) x {zero-rows avoiding v}), or
#      a use tile of a class j (inside Pi_j), host i = 0 or i > j (acyclic);
#   every class j >= 1 has >= 2 use tiles (fan-out >= 2) and >= 2 tiles of its own (at least one gate).
# A circuit with s gates and J shared gates gives such a system with  #input tiles + #use tiles = s + 1 + J.
import sys, itertools, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from layer import graph, GR

def solve(nv, edges, R, J, U, dump=None):
    mis = graph(nv, edges)
    A, B = len(edges), len(mis)
    cnt = [0]
    def nw():
        cnt[0] += 1; return cnt[0]
    cl = []
    t = [[nw() for v in range(nv)] for r in range(R)]
    T = R + U
    rho = [[nw() for e in range(A)] for r in range(T)]
    gam = [[nw() for m in range(B)] for r in range(T)]
    lam = [[nw() for l in range(J + 1)] for r in range(T)]          # host class
    tg = [None] * R + [[None] + [nw() for j in range(1, J + 1)] for u in range(U)]   # target class of a use tile
    c = [[[nw() for m in range(B)] for e in range(A)] for r in range(T)]
    PR = [None] + [[nw() for e in range(A)] for i in range(1, J + 1)]
    PC = [None] + [[nw() for m in range(B)] for i in range(1, J + 1)]
    for r in range(T):
        cl.append(lam[r][:])
        for a, b in itertools.combinations(range(J + 1), 2): cl.append([-lam[r][a], -lam[r][b]])
        for e in range(A):
            for m in range(B):
                x = c[r][e][m]
                cl.append([-x, rho[r][e]]); cl.append([-x, gam[r][m]]); cl.append([x, -rho[r][e], -gam[r][m]])
        for i in range(1, J + 1):
            for e in range(A): cl.append([-rho[r][e], -lam[r][i], PR[i][e]])
            for m in range(B): cl.append([-gam[r][m], -lam[r][i], PC[i][m]])
    for r in range(R):
        cl.append(t[r][:])
        for v, w in itertools.combinations(range(nv), 2): cl.append([-t[r][v], -t[r][w]])
        for e, (u, v) in enumerate(edges):
            cl.append([-rho[r][e], t[r][u], t[r][v]])
        for m in range(B):
            for v in range(nv):
                if (mis[m] >> v) & 1: cl.append([-gam[r][m], -t[r][v]])
        if r + 1 < R:
            for v in range(nv):
                cl.append([-t[r][v]] + [t[r + 1][w] for w in range(v, nv)])
    for u in range(R, T):
        cl.append(tg[u][1:])
        for a, b in itertools.combinations(range(1, J + 1), 2): cl.append([-tg[u][a], -tg[u][b]])
        for j in range(1, J + 1):
            for e in range(A): cl.append([-rho[u][e], -tg[u][j], PR[j][e]])
            for m in range(B): cl.append([-gam[u][m], -tg[u][j], PC[j][m]])
            for i in range(1, j + 1): cl.append([-tg[u][j], -lam[u][i]])     # host is 0 or > target
    for e in range(A):
        for m in range(B):
            for i in range(0, J + 1):
                lits = []
                for r in range(T):
                    d = nw(); cl.append([-d, c[r][e][m]]); cl.append([-d, lam[r][i]]); cl.append([d, -c[r][e][m], -lam[r][i]]); lits.append(d)
                for a, b in itertools.combinations(lits, 2): cl.append([-a, -b])
                if i == 0: cl.append(lits)
                else: cl.append([-PR[i][e], -PC[i][m]] + lits)
    for j in range(1, J + 1):
        for lits in ([tg[u][j] for u in range(R, T)], [lam[r][j] for r in range(T)]):
            if len(lits) < 2: cl.append([]); continue
            enc = CardEnc.atleast(lits=lits, bound=2, top_id=cnt[0], encoding=EncType.seqcounter)
            cnt[0] = max(cnt[0], enc.nv); cl.extend(enc.clauses)
    if dump:
        with open(dump, 'w') as f:
            f.write('p cnf %d %d\n' % (cnt[0], len(cl)))
            for x in cl: f.write(' '.join(map(str, x)) + ' 0\n')
    s = Cadical153(bootstrap_with=cl)
    t0 = time.time()
    ok = s.solve()
    res = None
    if ok:
        mod = set(x for x in s.get_model() if x > 0)
        res = []
        for r in range(T):
            l = [l for l in range(J + 1) if lam[r][l] in mod][0]
            rows = [edges[e] for e in range(A) if rho[r][e] in mod]
            cols = [m for m in range(B) if gam[r][m] in mod]
            if r < R: ty = 'x%d' % [v for v in range(nv) if t[r][v] in mod][0]
            else: ty = 'USE class %d' % [j for j in range(1, J + 1) if tg[r][j] in mod][0]
            res.append(('host %d' % l, ty, rows, len(cols)))
    return ok, time.time() - t0, res, (cnt[0], len(cl))

if __name__ == '__main__':
    name = sys.argv[1]; s1 = int(sys.argv[2])       # s1 = s + 1 = (#input tiles + #use tiles) - J
    nv, ed = GR[name]
    for spec in sys.argv[3].split(','):
        J, x = map(int, spec.split(':'))             # J classes, x extra uses beyond 2J
        U = 2 * J + x; R = s1 + J - U
        ok, dt, res, sz = solve(nv, ed, R, J, U)
        print(name, 's+1=%d' % s1, 'J=%d' % J, 'uses=%d' % U, 'input tiles=%d' % R, 'SAT' if ok else 'UNSAT', '%.1fs' % dt, 'vars/clauses', sz, flush=True)
        if ok and len(sys.argv) > 4:
            for x in res: print('   ', x)
