"""SAT window resynthesis. winopt.py <circuit.json> <n> <k> <secs> [seed] [allownot]
circuit.json = {"gates": [[op,a,b],...], "out": w}  op 0 and, 1 or, 2 not. Saves improvements to <circuit>.best.json"""
import sys, json, random, time
from pysat.solvers import Cadical153
def tables(n, gates):
    N = 1 << n; full = (1 << N) - 1; W = []
    for i in range(n):
        m = 0
        for r in range(N):
            if r >> i & 1: m |= 1 << r
        W.append(m)
    for op, a, b in gates:
        W.append(W[a] & W[b] if op == 0 else (W[a] | W[b] if op == 1 else full & ~W[a]))
    return W
def synth(pats, targets, G, allow_not, rnd, budget):
    """pats: list of input tuples; targets: list of per-pattern bit lists; returns (gates, outsel) or None/'?'"""
    k = len(pats[0]); R = len(pats); s = Cadical153(); nv = [0]
    def V():
        nv[0] += 1; return nv[0]
    val = {}; meta = []
    for g in range(G):
        W = k + g
        t = V(); sa = [V() for _ in range(W)]; sb = [V() for _ in range(W)]; nt = V() if allow_not else None
        s.add_clause(sa); s.add_clause(sb)
        for X in (sa, sb):
            for i in range(W):
                for j in range(i + 1, W): s.add_clause([-X[i], -X[j]])
        for i in range(W):
            for j in range(i + 1):
                if i == j and allow_not: s.add_clause([-sa[i], -sb[j], nt])
                else: s.add_clause([-sa[i], -sb[j]])
        if allow_not:
            for i in range(W): s.add_clause([-nt, -sa[i], sb[i]])
        for r in range(R):
            Av = V(); Bv = V(); z = V(); val[W, r] = z
            for X, O in ((sa, Av), (sb, Bv)):
                for w in range(W):
                    if w < k: s.add_clause([-X[w], O] if pats[r][w] else [-X[w], -O])
                    else:
                        v = val[w, r]; s.add_clause([-X[w], -O, v]); s.add_clause([-X[w], O, -v])
            pre = [nt] if allow_not else []
            s.add_clause(pre + [-t, -z, Av]); s.add_clause(pre + [-t, -z, Bv]); s.add_clause(pre + [-t, z, -Av, -Bv])
            s.add_clause(pre + [t, z, -Av]); s.add_clause(pre + [t, z, -Bv]); s.add_clause(pre + [t, -z, Av, Bv])
            if allow_not: s.add_clause([-nt, z, Av]); s.add_clause([-nt, -z, -Av])
        meta.append((t, sa, sb, nt))
    osel = []
    for tg in targets:
        so = []
        for w in range(k + G):
            if w < k:
                if all(pats[r][w] == tg[r] for r in range(R)): so.append(V())
                else: so.append(None)
            else:
                x = V(); so.append(x)
                for r in range(R): s.add_clause([-x, val[w, r]] if tg[r] else [-x, -val[w, r]])
        s.add_clause([x for x in so if x]); osel.append(so)
    for g in range(G):
        w = k + g
        s.add_clause([meta[h][1][w] for h in range(g + 1, G)] + [meta[h][2][w] for h in range(g + 1, G)] + [so[w] for so in osel])
    if rnd is not None:
        try: s.set_phases([v if rnd.random() < .5 else -v for v in range(1, nv[0] + 1)])
        except Exception: pass
    s.conf_budget(budget); ok = s.solve_limited()
    if ok is None: return '?'
    if not ok: return None
    md = set(l for l in s.get_model() if l > 0); gates = []
    for (t, sa, sb, nt) in meta:
        a = next(i for i, x in enumerate(sa) if x in md); b = next(i for i, x in enumerate(sb) if x in md)
        gates.append((2, a, a) if (nt and nt in md) else (0 if t in md else 1, a, b))
    outs = [next(w for w, x in enumerate(so) if x and x in md) for so in osel]
    return gates, outs
def rebuild(n, gates, out, Wset, I, O, newg, outs):
    """returns new (gates, out), topologically sorted, dead gates dropped"""
    k = len(I); node = {}  # name -> (op, a, b) by names
    def nm(w): return ('o', w)
    omap = {}
    for o, sel in zip(O, outs): omap[n + o] = nm(I[sel]) if sel < k else ('n', sel - k)
    def ref(w): return omap.get(w, nm(w))
    for gi, (op, a, b) in enumerate(gates):
        if gi in Wset: continue
        node[nm(n + gi)] = (op, ref(a), ref(b))
    for j, (op, a, b) in enumerate(newg):
        f = lambda w: nm(I[w]) if w < k else ('n', w - k)
        node[('n', j)] = (op, f(a), f(b))
    order = []; idx = {nm(i): i for i in range(n)}
    def visit(x):
        if x in idx: return
        st = [(x, 0)]
        while st:
            y, ph = st.pop()
            if y in idx: continue
            op, a, b = node[y]
            if ph == 0:
                st.append((y, 1))
                for c in (a, b):
                    if c not in idx: st.append((c, 0))
            else:
                idx[y] = n + len(order); order.append((op, idx[a], idx[b]))
    root = ref(out); visit(root)
    return order, idx[root]
def run(path, n, kk, secs, seed, allow_not):
    rnd = random.Random(seed); d = json.load(open(path)); gates = [tuple(g) for g in d['gates']]; out = d['out']
    N = 1 << n; target = sum(1 << r for r in range(N) if bin(r).count('1') >= kk)
    assert tables(n, gates)[out] == target, 'start circuit wrong'
    t0 = time.time(); tries = 0; best = len(gates); print('start', best, flush=True)
    while time.time() - t0 < secs:
        tries += 1; G = len(gates); T = tables(n, gates)
        fan = [[] for _ in range(G)]
        for gi, (op, a, b) in enumerate(gates):
            for c in (a, b):
                if c >= n: fan[c - n].append(gi)
        dep = [0] * G
        for gi, (op, a, b) in enumerate(gates):
            m = 0
            for c in (a, b):
                if c >= n: m |= dep[c - n] | 1 << (c - n)
            dep[gi] = m
        size = rnd.randint(3, 9); W = {rnd.randrange(G)}
        while len(W) < size:
            nb = set()
            for g in W:
                for c in gates[g][1:]:
                    if c >= n: nb.add(c - n)
                nb.update(fan[g])
            nb -= W
            if not nb: break
            W.add(rnd.choice(sorted(nb)))
        while True:
            wm = sum(1 << g for g in W); add = [g for g in range(G) if g not in W and dep[g] & wm and any(dep[h] >> g & 1 for h in W)]
            if not add: break
            W.update(add)
        if len(W) > 11: continue
        I = sorted(set(c for g in W for c in gates[g][1:] if not (c >= n and c - n in W)))
        if len(I) > 11: continue
        O = sorted(g for g in W if n + g == out or any(f not in W for f in fan[g]))
        seen = {}
        for r in range(N):
            p = tuple(T[w] >> r & 1 for w in I)
            if p not in seen: seen[p] = tuple(T[n + o] >> r & 1 for o in O)
        pats = list(seen); targets = [[seen[p][j] for p in pats] for j in range(len(O))]
        plateau = rnd.random() < 0.3
        res = synth(pats, targets, len(W) - (0 if plateau else 1), allow_not, rnd if plateau else None, 20000)
        if res in (None, '?'): continue
        newg, outs = res
        g2, o2 = rebuild(n, gates, out, W, I, O, newg, outs)
        if tables(n, g2)[o2] != target: print('BUG rebuild mismatch'); continue
        if len(g2) <= len(gates):
            if len(g2) < best:
                best = len(g2); json.dump({'gates': g2, 'out': o2}, open(path.replace('.json', '') + '.best%d.json' % seed, 'w'))
                print('IMPROVED', best, 'tries', tries, round(time.time() - t0), flush=True)
            gates, out = g2, o2
    print('end', best, 'tries', tries, flush=True)
if __name__ == '__main__':
    run(sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5]) if len(sys.argv) > 5 else 1, len(sys.argv) > 6)
