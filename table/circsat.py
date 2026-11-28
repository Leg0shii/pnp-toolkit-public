"""Find a fan-in-two circuit (AND/OR, optionally NOT) of at most s gates that is right on given rows, by SAT.
rows: list of (tuple of n bools, target bool). Output = last gate. Returns [(op, [a, b])...] or None / 'TIMEOUT'."""
import itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType

def find(n, rows, s, allow_not=True, budget=2_000_000):
    cnt = [0]
    def nv():
        cnt[0] += 1; return cnt[0]
    cl = []
    R = len(rows)
    val = {}            # (wire, r) -> bool or var
    for w in range(n):
        for r, (x, _) in enumerate(rows):
            val[w, r] = bool(x[w])
    def eqv(sel, a, b):   # sel -> (a <-> b), a var, b var/bool
        if b is True: cl.append([-sel, a])
        elif b is False: cl.append([-sel, -a])
        else: cl.append([-sel, -a, b]); cl.append([-sel, a, -b])
    ops = {}; sa = {}; sb = {}
    for g in range(s):
        w = n + g
        isand, isor = nv(), nv()
        isnot = nv() if allow_not else None
        opl = [isand, isor] + ([isnot] if allow_not else [])
        cl.append(opl)
        for i in range(len(opl)):
            for j in range(i + 1, len(opl)):
                cl.append([-opl[i], -opl[j]])
        A = [nv() for _ in range(w)]; B = [nv() for _ in range(w)]
        for L in (A, B):
            cl.append(L)
            enc = CardEnc.atmost(L, 1, top_id=cnt[0], encoding=EncType.seqcounter)
            cl.extend(enc.clauses); cnt[0] = max(cnt[0], enc.nv)
        # symmetry: for AND/OR require a < b (index of A < index of B)
        for a in range(w):
            for b in range(a + 1):
                if allow_not:
                    cl.append([-A[a], -B[b], isnot])
                else:
                    cl.append([-A[a], -B[b]])
        ops[g] = (isand, isor, isnot); sa[g] = A; sb[g] = B
        for r in range(R):
            ia, ib, y = nv(), nv(), nv()
            for a in range(w):
                eqv(A[a], ia, val[a, r]); eqv(B[a], ib, val[a, r])
            cl.append([-isand, -y, ia]); cl.append([-isand, -y, ib]); cl.append([-isand, y, -ia, -ib])
            cl.append([-isor, y, -ia]); cl.append([-isor, y, -ib]); cl.append([-isor, -y, ia, ib])
            if allow_not:
                cl.append([-isnot, y, ia]); cl.append([-isnot, -y, -ia])
            val[w, r] = y
    for r, (_, t) in enumerate(rows):
        y = val[n + s - 1, r]
        cl.append([y] if t else [-y])
    S = Cadical153(bootstrap_with=cl)
    S.conf_budget(budget)
    res = S.solve_limited()
    if res is None: return "TIMEOUT"
    if not res: return None
    M = set(l for l in S.get_model() if l > 0)
    gates = []
    for g in range(s):
        isand, isor, isnot = ops[g]
        a = next(i for i, v in enumerate(sa[g]) if v in M)
        b = next(i for i, v in enumerate(sb[g]) if v in M)
        if isnot and isnot in M: gates.append(("not", [a]))
        else: gates.append(("and" if isand in M else "or", [a, b]))
    return gates

def evalc(n, gates, x):
    w = list(map(bool, x))
    for op, ins in gates:
        v = [w[i] if i < len(w) else False for i in ins]
        w.append(all(v) if op == "and" else any(v) if op == "or" else not (v[0] if v else False))
    return w[-1]

def full_check(n, f, gates):
    return all(evalc(n, gates, x) == f(x) for x in itertools.product([False, True], repeat=n))


def find_timed(n, rows, s, allow_not=True, seconds=60):
    """find() in a child process, killed after `seconds` (the solver holds the GIL, so no in-process timer)."""
    import multiprocessing as mp
    ctx = mp.get_context("fork")
    q = ctx.Queue()
    import circsat2
    p = ctx.Process(target=lambda: q.put(circsat2.find(n, rows, s, allow_not)))
    p.start(); p.join(seconds)
    if p.is_alive():
        p.kill(); p.join()
        return "TIMEOUT"
    try:
        return q.get(timeout=5)
    except Exception:
        return "TIMEOUT"
