"""Exact synthesis for AND/OR(/NOT) fan-in-two circuits, pair-selection encoding with 'every gate used'
symmetry breaking. Same interface as circsat.find."""
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType

def find(n, rows, s, allow_not=True, budget=None):
    cnt = [0]
    def nv():
        cnt[0] += 1; return cnt[0]
    cl = []
    R = len(rows)
    val = {(w, r): bool(x[w]) for w in range(n) for r, (x, _) in enumerate(rows)}
    sels = {}          # g -> list of (var, kind, a, b)
    uses = {w: [] for w in range(n + s)}
    def add(c):
        out = []
        for t in c:
            if t is True: return
            if t is False: continue
            out.append(t)
        cl.append(out)
    def neg(z): return (not z) if isinstance(z, bool) else -z
    for g in range(s):
        w = n + g
        lst = []
        for a in range(w):
            for b in range(a + 1, w):
                for kind in ("and", "or"):
                    lst.append((nv(), kind, a, b))
            if allow_not and a >= n or (allow_not and a < n):
                lst.append((nv(), "not", a, None))
        vs = [x for x, *_ in lst]
        cl.append(vs)
        enc = CardEnc.atmost(vs, 1, top_id=cnt[0], encoding=EncType.seqcounter)
        cl.extend(enc.clauses); cnt[0] = max(cnt[0], enc.nv)
        for x, kind, a, b in lst:
            uses[a].append(x)
            if b is not None: uses[b].append(x)
        for r in range(R):
            val[w, r] = nv()
        for x, kind, a, b in lst:
            for r in range(R):
                y = val[w, r]; A = val[a, r]
                if kind == "not":
                    add([-x, y, A]); add([-x, neg(y), neg(A)])
                    continue
                B = val[b, r]
                if kind == "and":
                    add([-x, neg(y), A]); add([-x, neg(y), B]); add([-x, y, neg(A), neg(B)])
                else:
                    add([-x, y, neg(A)]); add([-x, y, neg(B)]); add([-x, neg(y), A, B])
        sels[g] = lst
    for g in range(s - 1):        # every gate but the output is read by a later gate
        cl.append(uses[n + g])
    for r, (_, t) in enumerate(rows):
        y = val[n + s - 1, r]
        cl.append([y] if t else [-y])
    S = Cadical153(bootstrap_with=cl)
    if budget:
        S.conf_budget(budget); res = S.solve_limited()
        if res is None: return "TIMEOUT"
    else:
        res = S.solve()
    if not res: return None
    M = set(l for l in S.get_model() if l > 0)
    gates = []
    for g in range(s):
        x, kind, a, b = next(t for t in sels[g] if t[0] in M)
        gates.append((kind, [a] if b is None else [a, b]))
    return gates
