"""Smallest monotone (AND/OR, fan-in <= 2) circuit representing an n-by-m bipartite graph, by SAT.
repsat.py n m mask s  -> prints a circuit with at most s gates as JSON, or UNSAT.
Inputs: wires 0..n-1 (left), n..n+m-1 (right); point (u,v) has exactly wires u and n+v on."""
import sys, json, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc

def solve(n, m, mask, s, timeout=None):
    pts = [(u, v) for u in range(n) for v in range(m)]
    tgt = [bool((mask >> (m * u + v)) & 1) for u, v in pts]
    N = n + m
    if s == 0:
        for w in range(N):
            if all((u == w or n + v == w) == t for (u, v), t in zip(pts, tgt)):
                return [], w
        if not any(tgt): return [], N   # missing wire reads false
        return None
    cnt = [0]
    def nv():
        cnt[0] += 1; return cnt[0]
    cl = []
    val = {}
    for w in range(N):
        for k, (u, v) in enumerate(pts):
            val[w, k] = (u == w or n + v == w)       # constants
    def lit(w, k):
        x = val[w, k]
        return x
    op = {}; sel = {}
    for g in range(s):
        w = N + g
        op[g] = nv()   # true = AND
        pairs = [(a, b) for a in range(w) for b in range(a + 1, w)]
        sl = []
        for a, b in pairs:
            x = nv(); sel[g, a, b] = x; sl.append(x)
        cl.append(sl)
        for i in range(len(sl)):
            for j in range(i + 1, len(sl)):
                pass
        cl.extend(CardEnc.atmost(sl, 1, top_id=cnt[0]).clauses) if False else None
        for k in range(len(pts)):
            val[w, k] = nv()
        for (a, b), x in zip(pairs, sl):
            for k in range(len(pts)):
                y = val[w, k]; A = val[a, k]; B = val[b, k]
                # AND: y <-> A & B ; OR: y <-> A | B
                def L(z, pos=True):
                    if isinstance(z, bool): return z if pos else (not z)
                    return z if pos else -z
                def add(c):
                    out = []
                    for t in c:
                        if t is True: return
                        if t is False: continue
                        out.append(t)
                    cl.append(out)
                o = op[g]
                # AND case (o true)
                add([-x, -o, L(A), -y]); add([-x, -o, L(B), -y]); add([-x, -o, L(A, False), L(B, False), y])
                # OR case (o false)
                add([-x, o, L(A, False), y]); add([-x, o, L(B, False), y]); add([-x, o, L(A), L(B), -y])
    # output = last gate
    for k, t in enumerate(tgt):
        y = val[N + s - 1, k]
        cl.append([y] if t else [-y])
    S = Cadical153(bootstrap_with=cl)
    if timeout:
        S.conf_budget(int(timeout * 20000))
        r = S.solve_limited()
        if r is None: return 'TIMEOUT'
        if not r: return None
    elif not S.solve():
        return None
    M = set(l for l in S.get_model() if l > 0)
    gates = []
    for g in range(s):
        w = N + g
        a, b = next((a, b) for a in range(w) for b in range(a + 1, w) if sel[g, a, b] in M)
        gates.append(("and" if op[g] in M else "or", [a, b]))
    return gates, N + s - 1

def check(n, m, mask, gates, out):
    for u in range(n):
        for v in range(m):
            w = [i == u or i == n + v for i in range(n + m)]
            for o, ins in gates:
                x = [w[i] if i < len(w) else False for i in ins]
                w.append(all(x) if o == "and" else any(x))
            if (w[out] if out < len(w) else False) != bool((mask >> (m * u + v)) & 1):
                return False
    return True

def minimum(n, m, mask, cap):
    """Least s <= cap with a circuit, or None (= more than cap)."""
    for s in range(0, cap + 1):
        r = solve(n, m, mask, s)
        if r:
            assert check(n, m, mask, *r)
            return s, r
    return None

if __name__ == "__main__":
    n, m, mask, s = map(int, sys.argv[1:5])
    r = solve(n, m, mask, s, float(sys.argv[5]) if len(sys.argv) > 5 else None)
    print("UNSAT" if r is None else "TIMEOUT" if r == "TIMEOUT" else json.dumps({"gates": r[0], "out": r[1], "ok": check(n, m, mask, *r)}))
