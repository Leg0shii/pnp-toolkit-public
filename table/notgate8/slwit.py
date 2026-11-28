"""Single-level monotone witness with shared ORs: p OR gates (unions of vertex sets), q AND gates
(complete bipartite A x B inside E), q-1 final ORs. Exact minimum of p + 2q - 1 by SAT."""
import json, re, sys, itertools, time, multiprocessing as mp
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); import bic
from pysat.solvers import Cadical153
N = 8
def build(E, p, q):
    nv = [0]
    def new(): nv[0] += 1; return nv[0]
    cl = []
    adj = set(); [adj.update([(a, b), (b, a)]) for a, b in E]
    mem = {}                      # mem[w][v] : literal or bool
    for w in range(N):
        for v in range(N): mem[w, v] = (w == v)
    selrec = {}
    def side(nw, tag):
        """a one-hot pick among wires 0..nw-1; returns membership lits per vertex"""
        s = [new() for _ in range(nw)]
        cl.append(s)
        for x, y in itertools.combinations(s, 2): cl.append([-x, -y])
        out = []
        for v in range(N):
            o = new(); out.append(o)
            big = [-o]
            for j in range(nw):
                m = mem[j, v]
                if m is True: cl.append([-s[j], o]); big.append(s[j])
                elif m is False: cl.append([-s[j], -o])
                else:
                    cl.append([-s[j], -m, o]); cl.append([-s[j], m, -o])
            # o -> some selected... implied by one-hot + clauses above
        selrec[tag] = s
        return out, s
    for g in range(p):
        w = N + g
        L, sl_ = side(w, ('orL', g)); R, sr_ = side(w, ('orR', g))
        for j in range(w):          # symmetry: left index < right index
            for l in range(j + 1):
                cl.append([-sl_[j], -sr_[l]])
        for v in range(N):
            o = new(); mem[w, v] = o
            cl += [[-L[v], o], [-R[v], o], [-o, L[v], R[v]]]
    W = N + p
    cov = {e: [] for e in E}
    uses = {w: [] for w in range(N, W)}
    for g in range(p):
        for w in range(N, N + g):
            uses[w] += [selrec['orL', g][w], selrec['orR', g][w]]
    for a in range(q):
        A, sa = side(W, ('A', a)); Bm, sb = side(W, ('B', a))
        for w in range(N, W): uses[w] += [sa[w], sb[w]]
        for u in range(N):
            for v in range(N):
                if (u, v) not in adj: cl.append([-A[u], -Bm[v]])
        for (u, v) in E:
            d1, d2 = new(), new()
            cl += [[-d1, A[u]], [-d1, Bm[v]], [-d2, A[v]], [-d2, Bm[u]]]
            cov[(u, v)] += [d1, d2]
    for e in E: cl.append(cov[e])
    for w in range(N, W): cl.append(uses[w])
    return cl, selrec
def solve(E, p, q, timeout=60):
    cl, selrec = build(E, p, q)
    def work(qu):
        S = Cadical153(bootstrap_with=cl); r = S.solve()
        qu.put((r, [v for v in S.get_model() if v > 0] if r else None))
    qu = mp.Queue(); pr = mp.Process(target=work, args=(qu,)); pr.start()
    try: res, model = qu.get(timeout=timeout)
    except Exception: res, model = None, None
    if pr.is_alive(): pr.kill()
    pr.join(5)
    if not res: return res, None
    mod = set(model)
    pick = lambda tag: next(j for j, s in enumerate(selrec[tag]) if s in mod)
    gates = [('or', (pick(('orL', g)), pick(('orR', g)))) for g in range(p)]
    ands = []
    for a in range(q):
        gates.append(('and', (pick(('A', a)), pick(('B', a))))); ands.append(N + len(gates) - 1)
    w = ands[0]
    for x in ands[1:]:
        gates.append(('or', (w, x))); w = N + len(gates) - 1
    return True, gates
def check(E, gates):
    for m in range(1 << N):
        w = [(m >> i) & 1 for i in range(N)]
        for op, (a, b) in gates: w.append(w[a] & w[b] if op == 'and' else w[a] | w[b])
        if w[-1] != int(any((m >> a & 1) and (m >> b & 1) for a, b in E)): return False
    return True
def best(E, timeout=60):
    """exact single-level minimum (below = 'UNSAT' means proven minimal in this class)"""
    M = bic.best_cover(E)[0]; cur = bic.circuit(E, n=N)[1]; T = M - 1; status = '?'
    while T >= 1:
        found = False; allunsat = True
        for q in range(1, (T + 1) // 2 + 1):
            p = T - (2 * q - 1)
            if p < 0: continue
            r, g = solve(E, p, q, timeout)
            if r:
                assert check(E, g) and len(g) == T; cur = g; found = True; break
            if r is None: allunsat = False
        if not found:
            status = 'UNSAT' if allunsat else 'TIMEOUT'; break
        T -= 1
    return M, cur, status
if __name__ == '__main__':
    if sys.argv[1] == 'test':
        E = list(itertools.combinations(range(7), 2)); t = time.time()
        M, g, st = best(E); print('K7 bic', M, 'best', len(g), st, round(time.time() - t, 1)); sys.exit()
    part, nparts, tmo = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
    d = json.load(open('/home/user/data/gaps5.json'))
    wd = d.get('withdrawn', {})
    todo = []
    for g in d['gaps']:
        if not g.get('title', '').startswith('At fan-in two, one NOT gate saves nothing'): continue
        if g['id'] in wd: continue
        nums = [int(v) for v in re.search(r'\(\[([0-9, ]+)\] : List ℕ\)', g['statement'])[1].split(',')]
        todo.append((g['id'], [(nums[2 * i], nums[2 * i + 1]) for i in range(len(nums) // 2)], g['pr_open']))
    P1 = [10648, 10650, 10618, 10620, 10694, 10580]
    P2 = [10582, 10584, 10632, 10466, 10542, 10544, 10558, 10562, 10598, 10642, 10480, 10484, 10566, 10614, 10460, 10534, 10452]
    def pr(t):
        n = int(t[0].split('-')[-1])
        return (0 if n in P1 else 1 if n in P2 else 2 if not t[2] else 3, len(t[1]))
    todo.sort(key=pr)
    out = open('sl_%d.jsonl' % part, 'a')
    for n, (gid, E, po) in enumerate(todo):
        if n % nparts != part: continue
        t0 = time.time(); M, g, st = best(E, tmo)
        out.write(json.dumps(dict(id=gid, m=len(E), bic=M, best=len(g), below=st, gates=g, pr=po, secs=round(time.time() - t0))) + '\n'); out.flush()
        print(gid, 'm', len(E), 'bic', M, 'best', len(g), st, 'pr', po, round(time.time() - t0), flush=True)
