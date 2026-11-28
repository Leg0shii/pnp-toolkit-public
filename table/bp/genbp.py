"""genbp.py: branching-program FIND steps (upstream Defs/BranchingProgram.lean + Library/Helpers/ReplayBP.lean, #22022).

  python3 genbp.py STMT_FILE MODULE OUT.lean      (or: genbp.py --table N T S  to print the program only)

STMT is the posted statement `PEqualNP.BranchingProgram.HasBPSize n (fun x : Fin n → Bool => BODY) s` (namespaces optional).
BODY is evaluated in Python by a small Lean-expression interpreter (x i, xor, &&, ||, !, not, if-then-else, let, decide,
comparisons, + - * / % ^, Nat.testBit / .testBit, ∑ i : Fin n, sums, List.ofFn x counts, true/false, numerals).
Program: a minimum reduced OBDD over all variable orders (subset DP, numpy), states numbered level by level (so it is
forward), checked in Python against the table with a mirror of bpOut. Proof: hasBPSize_of_colReplay P (by decide +kernel),
the shape of upstream methods/find/example-bp-tree16. Exit 2 when the best OBDD has more than s states."""
import re, sys, itertools
import numpy as np

# ---------------- Lean subset interpreter ----------------
TOK = re.compile(r"\s*(∑|→|≤|≥|≠|&&|\|\||==|!=|<=|>=|:=|\^\^\^|&&&|\|\|\||<<<|>>>|[()\[\],:;+\-*/%^<>=!.]|[A-Za-z_][A-Za-z_0-9.']*|\d+|ℕ|·)")

def tokens(s):
    out, i = [], 0
    s = s.strip()
    while i < len(s):
        m = TOK.match(s, i)
        if not m or m.end() == i:
            raise ValueError("cannot read at: " + s[i:i + 30])
        out.append(m.group(1)); i = m.end()
        while i < len(s) and s[i].isspace(): i += 1
    return out

class P:
    def __init__(self, ts): self.t, self.i = ts, 0
    def peek(self, k=0): return self.t[self.i + k] if self.i + k < len(self.t) else None
    def eat(self, x=None):
        v = self.peek()
        if x is not None and v != x: raise ValueError(f"expected {x}, got {v} at {self.i}")
        self.i += 1; return v
    # each node is a function env -> value
    def expr(self):
        v = self.peek()
        if v == "if":
            self.eat(); c = self.expr(); self.eat("then"); a = self.expr(); self.eat("else"); b = self.expr()
            return lambda e: a(e) if c(e) else b(e)
        if v == "let":
            self.eat(); name = self.eat()
            if self.peek() == ":":
                self.eat(); self.typ()
            self.eat(":="); val = self.expr()
            if self.peek() == ";": self.eat()
            body = self.expr()
            return lambda e: body({**e, name: val(e)})
        if v == "∑":
            self.eat(); var = self.eat(); self.eat(":"); self.eat("Fin"); n = self.atom(); self.eat(",")
            body = self.expr()
            return lambda e: sum(body({**e, var: k}) for k in range(n(e)))
        return self.orx()
    def typ(self):
        depth = 0
        while self.peek() is not None and not (depth == 0 and self.peek() in (":=", ")", ",")):
            if self.peek() == "(": depth += 1
            if self.peek() == ")": depth -= 1
            self.eat()
    def orx(self):
        a = self.andx()
        while self.peek() == "||":
            self.eat(); b = self.andx(); a = (lambda a, b: lambda e: bool(a(e)) or bool(b(e)))(a, b)
        return a
    def andx(self):
        a = self.cmp()
        while self.peek() == "&&":
            self.eat(); b = self.cmp(); a = (lambda a, b: lambda e: bool(a(e)) and bool(b(e)))(a, b)
        return a
    def cmp(self):
        a = self.add()
        ops = {"==": lambda x, y: x == y, "=": lambda x, y: x == y, "!=": lambda x, y: x != y, "≠": lambda x, y: x != y,
               "<": lambda x, y: x < y, "<=": lambda x, y: x <= y, "≤": lambda x, y: x <= y,
               ">": lambda x, y: x > y, ">=": lambda x, y: x >= y, "≥": lambda x, y: x >= y}
        if self.peek() in ops:
            f = ops[self.eat()]; b = self.add()
            return lambda e: f(a(e), b(e))
        return a
    def add(self):
        a = self.mul()
        while self.peek() in ("+", "-"):
            op = self.eat(); b = self.mul()
            a = (lambda a, b, op: (lambda e: a(e) + b(e)) if op == "+" else (lambda e: max(0, a(e) - b(e))))(a, b, op)
        return a
    def mul(self):
        a = self.pw()
        while self.peek() in ("*", "/", "%"):
            op = self.eat(); b = self.pw()
            a = (lambda a, b, op: (lambda e: a(e) * b(e)) if op == "*" else (lambda e: a(e) // b(e) if b(e) else 0) if op == "/" else (lambda e: a(e) % b(e) if b(e) else a(e)))(a, b, op)
        return a
    def pw(self):
        a = self.app()
        if self.peek() == "^":
            self.eat(); b = self.pw(); return lambda e: a(e) ** b(e)
        return a
    def starts_atom(self):
        v = self.peek()
        return v is not None and (v == "(" or v.isdigit() or v in ("true", "false") or
                                  (re.match(r"[A-Za-z_]", v) and v not in ("then", "else", "if", "let", "fun")))
    def app(self):
        v = self.peek()
        if v in ("!", "not", "Bool.not", "¬"):
            self.eat(); a = self.app(); return lambda e: not a(e)
        if v == "decide":
            self.eat(); a = self.atom(); return a
        if v in ("xor", "Bool.xor"):
            self.eat(); a = self.atom(); b = self.atom(); return lambda e: bool(a(e)) != bool(b(e))
        if v in ("Nat.testBit",):
            self.eat(); a = self.atom(); b = self.atom(); return lambda e: (a(e) >> b(e)) & 1 == 1
        if v in ("Bool.toNat", "Nat.ofBool"):
            self.eat(); a = self.atom(); return lambda e: int(bool(a(e)))
        if v in ("min", "Nat.min", "max", "Nat.max"):
            self.eat(); a = self.atom(); b = self.atom(); f = min if "min" in v else max
            return lambda e: f(a(e), b(e))
        if v == "x":
            self.eat(); a = self.atom(); return lambda e: e["x"][a(e)]
        return self.atom()
    def atom(self):
        v = self.eat()
        if v == "(":
            a = self.expr()
            if self.peek() == ":":
                self.eat(); self.typ()
            self.eat(")")
            node = a
        elif v.isdigit():
            k = int(v); node = lambda e: k
        elif v == "true": node = lambda e: True
        elif v == "false": node = lambda e: False
        elif v == "List.ofFn":
            self.eat("x") if self.peek() == "x" else None
            node = lambda e: list(e["x"])
        else:
            name = v
            node = lambda e: e[name]
        while self.peek() == "." or (self.peek() or "").startswith("."):
            self.eat(".") if self.peek() == "." else None
            meth = self.eat()
            if meth == "testBit":
                b = self.atom(); node = (lambda a, b: lambda e: (a(e) >> b(e)) & 1 == 1)(node, b)
            elif meth == "count":
                b = self.atom(); node = (lambda a, b: lambda e: a(e).count(b(e)))(node, b)
            elif meth == "length":
                node = (lambda a: lambda e: len(a(e)))(node)
            else:
                raise ValueError("unknown method " + meth)
        return node

R_STMT = re.compile(r"^\s*(?:PEqualNP\.BranchingProgram\.)?HasBPSize\s+(\d+)\s+\(fun\s+x\s*:\s*Fin\s+(\d+)\s*→\s*Bool\s*=>\s*(.*)\)\s+(\d+)\s*$", re.S)

def parse_stmt(st):
    m = R_STMT.match(" ".join(st.split()))
    if not m or m.group(1) != m.group(2):
        raise ValueError("not a HasBPSize n (fun x : Fin n → Bool => ...) s statement")
    n, body, s = int(m.group(1)), m.group(3), int(m.group(4))
    p = P(tokens(body)); f = p.expr()
    if p.i != len(p.t): raise ValueError("trailing tokens: " + " ".join(p.t[p.i:p.i + 8]))
    T = 0
    for k in range(1 << n):
        if f({"x": [bool((k >> i) & 1) for i in range(n)]}): T |= 1 << k
    return n, T, s

# ---------------- minimum OBDD over orders ----------------
def _tab(n, T):
    return np.array([(T >> k) & 1 for k in range(1 << n)], dtype=np.uint8).reshape((2,) * n)   # axis j = bit n-1-j

def _levels(n, tab, order):
    """Unique rows per level for the order (top first): list of 2D arrays, level i rows over the remaining vars."""
    t = np.transpose(tab, [n - 1 - v for v in order]).reshape(1, 1 << n)
    out = []
    for i in range(n):
        t = np.unique(t, axis=0); out.append(t)
        h = t.shape[1] // 2
        t = np.concatenate([t[:, :h], t[:, h:]])
    return out

def size_of(n, tab, order):
    tot = 0
    for t in _levels(n, tab, order):
        h = t.shape[1] // 2
        tot += int(np.any(t[:, :h] != t[:, h:], axis=1).sum())
    return tot

def _exact(n, tab):
    """Subset DP (exact): cost(B) = min nodes of the top set B; width = subfunctions after B that depend on v."""
    def w(B, v):
        rest = [u for u in range(n) if u not in B]
        t = np.transpose(tab, [n - 1 - u for u in B] + [n - 1 - u for u in rest]).reshape(1 << len(B), 1 << len(rest))
        sub = np.unique(t, axis=0); j = rest.index(v)
        sh = sub.reshape((sub.shape[0],) + (2,) * len(rest))
        a0 = np.take(sh, 0, axis=1 + j); a1 = np.take(sh, 1, axis=1 + j)
        return int(np.any(a0.reshape(len(sub), -1) != a1.reshape(len(sub), -1), axis=1).sum())
    cost = {0: (0, [])}
    for size in range(1, n + 1):
        for comb in itertools.combinations(range(n), size):
            m = sum(1 << v for v in comb); best = (1 << 60, None)
            for v in comb:
                c, order = cost[m & ~(1 << v)]
                c2 = c + w(order, v)
                if c2 < best[0]: best = (c2, order + [v])
            cost[m] = best
    return cost[(1 << n) - 1]

def _sift(n, tab, order, target=0, deadline=None):
    """Rudell sifting until no improvement (or best <= target, or the deadline): each variable to its best position."""
    import time
    best = size_of(n, tab, order); improved = best > target
    while improved:
        improved = False
        for v in list(order):
            if best <= target or (deadline and time.time() > deadline): return best, order
            base = [u for u in order if u != v]
            for p in range(n):
                o = base[:p] + [v] + base[p:]
                c = size_of(n, tab, o)
                if c < best: best, order, improved = c, o, True
    return best, order

EXACT_MAX = 11

def best_obdd(n, T, starts=(), target=0, budget=240):
    """Exact for n <= EXACT_MAX. Above: the start orders (first-occurrence order of the statement first), stop as soon
    as one has <= target states, else sift from the best start within the time budget."""
    import time
    tab = _tab(n, T)
    if n <= EXACT_MAX:
        return _exact(n, tab)
    cands = [list(o) for o in starts] + [list(range(n)), list(range(n))[::-1]]
    scored = sorted((size_of(n, tab, o), o) for o in cands)
    if scored[0][0] <= target:
        return scored[0]
    return _sift(n, tab, scored[0][1], target, time.time() + budget)

def build(n, T, order):
    """Reduced OBDD for the order -> program [(var, lo, hi)], successors ('s', idx) or ('o', bool), level by level."""
    tab = _tab(n, T)
    lv = _levels(n, tab, order)
    ref = [dict() for _ in range(n + 1)]       # level -> row bytes -> ('o', b) | ('n', level, key)
    ref[n][bytes([0])] = ("o", False); ref[n][bytes([1])] = ("o", True)
    nodes = {}
    for i in range(n - 1, -1, -1):
        h = lv[i].shape[1] // 2
        for row in lv[i]:
            a, b = row[:h].tobytes(), row[h:].tobytes()
            k = row.tobytes()
            if a == b:
                ref[i][k] = ref[i + 1][a]
            else:
                ref[i][k] = ("n", i, k); nodes[(i, k)] = (order[i], ref[i + 1][a], ref[i + 1][b])
    root = ref[0][lv[0][0].tobytes()]
    if root[0] == "o":
        return [] if not root[1] else [(0, ("o", True), ("o", True))]
    # reachable nodes from the root, numbered by level (forward)
    seen, stack = set(), [root]
    while stack:
        r = stack.pop()
        if r[0] != "n" or (r[1], r[2]) in seen: continue
        seen.add((r[1], r[2])); _, lo, hi = nodes[(r[1], r[2])]; stack += [lo, hi]
    keys = sorted(seen, key=lambda q: q[0])
    idx = {q: j for j, q in enumerate(keys)}
    conv = lambda r: r if r[0] == "o" else ("s", idx[(r[1], r[2])])
    prog = [(nodes[q][0], conv(nodes[q][1]), conv(nodes[q][2])) for q in keys]
    assert idx[(root[1], root[2])] == 0
    return prog

def check(n, T, prog):
    """Mirror of bpOut + forwardB."""
    L = len(prog); full = (1 << (1 << n)) - 1
    ins = []
    for i in range(n):
        c = 0
        for k in range(1 << n):
            if (k >> i) & 1: c |= 1 << k
        ins.append(c)
    for i, (v, lo, hi) in enumerate(prog):
        for nx in (lo, hi):
            if nx[0] == "s" and not (i < nx[1] < L): return False
        if v >= n: return False
    cols = [0] * L
    col = lambda nx: (full if nx[1] else 0) if nx[0] == "o" else cols[nx[1]]
    for i in range(L - 1, -1, -1):
        v, lo, hi = prog[i]
        cols[i] = (ins[v] & col(hi)) | ((full ^ ins[v]) & col(lo))
    return (cols[0] if L else 0) == T

# ---------------- merge search (programs below the best OBDD) ----------------
def _cols(n, nodes, root):
    """nodes: dict id -> (var, lo, hi), refs ('s', id) | ('o', b). Function column of every node (memoized)."""
    full = (1 << (1 << n)) - 1
    ins = [sum(1 << k for k in range(1 << n) if (k >> i) & 1) for i in range(n)]
    memo = {}
    def col(r):
        if r[0] == "o": return full if r[1] else 0
        q = r[1]
        if q in memo: return memo[q]
        v, lo, hi = nodes[q]
        c = (ins[v] & col(hi)) | ((full ^ ins[v]) & col(lo)); memo[q] = c; return c
    col(("s", root))
    return memo, ins, full

def _topo(nodes, root):
    """Reachable node ids in a topological order, or None on a cycle."""
    order, state = [], {}
    def visit(q):
        st = state.get(q)
        if st == 1: return False
        if st == 2: return True
        state[q] = 1
        for r in nodes[q][1:]:
            if r[0] == "s" and not visit(r[1]): return False
        state[q] = 2; order.append(q); return True
    import sys as _s
    _s.setrecursionlimit(100000)
    if not visit(root): return None
    return order[::-1]

def _care(n, nodes, topo, ins, full):
    care = {q: 0 for q in topo}; care[topo[0]] = full
    for q in topo:
        v, lo, hi = nodes[q]
        for r, m in ((lo, full ^ ins[v]), (hi, ins[v])):
            if r[0] == "s": care[r[1]] |= care[q] & m
    return care

def _cof(n, t, v, b):
    """Cofactor x_v = b as a function of all n variables (independent of x_v)."""
    r = 0
    m = 1 << v
    for k in range(1 << n):
        if (t >> ((k | m) if b else (k & ~m))) & 1: r |= 1 << k
    return r

def free_build(n, T, order, seed=0):
    """Free BDD (each path its own variable order): at each new subfunction pick the essential variable whose new
    cofactors have the smallest OBDD estimate (best order restricted); hash-consed by function, so states are shared."""
    import random
    rnd = random.Random(seed)
    full = (1 << (1 << n)) - 1
    est_memo = {}
    def est(t):
        if t in (0, full): return 0
        if t not in est_memo: est_memo[t] = size_of(n, _tab(n, t), order)
        return est_memo[t]
    nodes, ids = {}, {}
    def ref(t):
        if t == 0: return ("o", False)
        if t == full: return ("o", True)
        if t in ids: return ("s", ids[t])
        best = None
        for v in range(n):
            c0, c1 = _cof(n, t, v, 0), _cof(n, t, v, 1)
            if c0 == c1: continue
            sc = sum(est(c) for c in (c0, c1) if c not in ids) + rnd.random() * 0.5
            if best is None or sc < best[0]: best = (sc, v, c0, c1)
        _, v, c0, c1 = best
        q = len(ids); ids[t] = q
        nodes[q] = (v, ref(c0), ref(c1))
        return ("s", q)
    root = ref(T)
    if root[0] == "o":
        return [] if not root[1] else [(0, ("o", True), ("o", True))]
    topo = _topo(nodes, root[1]); idx = {q: i for i, q in enumerate(topo)}
    conv = lambda r: r if r[0] == "o" else ("s", idx[r[1]])
    prog = [(nodes[q][0], conv(nodes[q][1]), conv(nodes[q][2])) for q in topo]
    assert check(n, T, prog)
    return prog

def merge_search(n, T, prog, target, budget=120, seed=0):
    """Greedy merges with don't-cares: a state q is replaced by a sink or another state p whose function agrees with
    q's on every input that reaches q (and no cycle appears). Every accepted step keeps the root function = T."""
    import random, time
    rnd = random.Random(seed); t_end = time.time() + budget
    nodes = {i: (v, lo, hi) for i, (v, lo, hi) in enumerate(prog)}; root = 0
    improved = True
    while improved and len(nodes) > target and time.time() < t_end:
        improved = False
        topo = _topo(nodes, root); F, ins, full = _cols(n, nodes, root)
        care = _care(n, nodes, topo, ins, full)
        qs = topo[1:]; rnd.shuffle(qs)
        for q in qs:
            cq = care[q]; fq = F[q]
            repl = None
            if fq & cq == 0: repl = ("o", False)
            elif fq & cq == cq: repl = ("o", True)
            else:
                cands = [p for p in topo if p != q and (F[p] ^ fq) & cq == 0]
                rnd.shuffle(cands)
                for p in cands:
                    trial = {k: tuple(("s", p) if r == ("s", q) else r for r in (val[1], val[2])) for k, val in nodes.items() if k != q}
                    trial = {k: (nodes[k][0],) + trial[k] for k in trial}
                    if _topo(trial, root) is not None:
                        repl = ("s", p); break
            if repl is None: continue
            new = {}
            for k, (v, lo, hi) in nodes.items():
                if k == q: continue
                new[k] = (v, repl if lo == ("s", q) else lo, repl if hi == ("s", q) else hi)
            reach = _topo(new, root)
            if reach is None: continue
            new = {k: new[k] for k in reach}
            Fn, _, _ = _cols(n, new, root)
            if Fn[root] != T: continue
            nodes = new; improved = True
            break
    topo = _topo(nodes, root); idx = {q: i for i, q in enumerate(topo)}
    conv = lambda r: r if r[0] == "o" else ("s", idx[r[1]])
    out = [(nodes[q][0], conv(nodes[q][1]), conv(nodes[q][2])) for q in topo]
    assert check(n, T, out)
    return out

def sat_bp(n, T, S, budget=300):
    """Exact search: a forward program with at most S states computing T (pysat CaDiCaL, time budget). -> prog | None."""
    import threading
    from pysat.solvers import Cadical153
    from pysat.card import CardEnc, EncType
    from pysat.formula import IDPool
    pool = IDPool(); V = lambda *a: pool.id(a)
    K = 1 << n; cl = []
    succ = lambda q: list(range(q + 1, S)) + ["F", "T"]
    for q in range(S):
        cl += CardEnc.equals([V("s", q, v) for v in range(n)], 1, vpool=pool, encoding=EncType.pairwise).clauses
        for side in "lh":
            cl += CardEnc.equals([V(side, q, j) for j in succ(q)], 1, vpool=pool, encoding=EncType.pairwise).clauses
    def val(j, k):
        return None if j in ("F", "T") else V("v", j, k)
    for q in range(S):
        for k in range(K):
            for side, hv in (("l", V("lv", q, k)), ("h", V("hv", q, k))):
                for j in succ(q):
                    a = V(side, q, j)
                    if j == "F": cl.append([-a, -hv])
                    elif j == "T": cl.append([-a, hv])
                    else:
                        w = V("v", j, k); cl += [[-a, -hv, w], [-a, hv, -w]]
            x = V("v", q, k)
            for v in range(n):
                y = V("hv", q, k) if (k >> v) & 1 else V("lv", q, k)
                sv = V("s", q, v); cl += [[-sv, -x, y], [-sv, x, -y]]
    for k in range(K):
        cl.append([V("v", 0, k)] if (T >> k) & 1 else [-V("v", 0, k)])
    s = Cadical153(bootstrap_with=cl)
    timer = threading.Timer(budget, s.interrupt); timer.start()
    try:
        r = s.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
    if not r:
        s.delete(); return None
    m = set(l for l in s.get_model() if l > 0); s.delete()
    def pick(side, q):
        for j in succ(q):
            if V(side, q, j) in m:
                return ("o", j == "T") if j in ("F", "T") else ("s", j)
    nodes = {q: (next(v for v in range(n) if V("s", q, v) in m), pick("l", q), pick("h", q)) for q in range(S)}
    topo = _topo(nodes, 0); idx = {q: i for i, q in enumerate(topo)}
    conv = lambda r: r if r[0] == "o" else ("s", idx[r[1]])
    prog = [(nodes[q][0], conv(nodes[q][1]), conv(nodes[q][2])) for q in topo]
    assert check(n, T, prog)
    return prog

def lean_prog(prog):
    nx = lambda x: f"Next.out {'true' if x[1] else 'false'}" if x[0] == "o" else f"Next.state {x[1]}"
    return "[" + ", ".join(f"⟨{v}, {nx(lo)}, {nx(hi)}⟩" for v, lo, hi in prog) + "]"

def solve(n, T, s, starts=()):
    full = (1 << (1 << n)) - 1
    if T == 0: return []
    if T == full: return [(0, ("o", True), ("o", True))]
    size, order = best_obdd(n, T, starts, target=s)
    prog = build(n, T, order)
    assert len(prog) == size, (len(prog), size)
    assert check(n, T, prog)
    if len(prog) > s:            # below the best OBDD: merge search with don't-cares, a few restarts
        import os, time
        t_end = time.time() + int(os.environ.get("BP_MERGE_SECONDS", "240"))
        best, k = prog, 0
        while len(best) > s and time.time() < t_end:
            start = prog if k == 0 else free_build(n, T, order, seed=k)
            cand = merge_search(n, T, start, s, max(5, t_end - time.time()), seed=k); k += 1
            if len(cand) < len(best): best = cand
        if len(best) > s and n <= int(os.environ.get("BP_SAT_MAXN", "6")):
            p = sat_bp(n, T, s, max(30, t_end - time.time() + 300))
            if p is not None: best = p
        prog = best
    return prog

def first_order(stmt, n):
    """Variables in order of first occurrence (x i) in the statement, then the rest: a good OBDD start."""
    seen = []
    for m in re.finditer(r"\bx (\d+)\b", stmt):
        v = int(m.group(1))
        if v < n and v not in seen: seen.append(v)
    return seen + [v for v in range(n) if v not in seen]

def emit(stmt, module, prog):
    st = " ".join(stmt.split())
    return ("import PEqualNP.Library.Helpers.ReplayBP\n\n"
            "-- Program: a minimum reduced OBDD over all variable orders; checked by one decide +kernel through\n"
            "-- hasBPSize_of_colReplay (Library/Helpers/ReplayBP, shape of methods/find/example-bp-tree16).\n"
            "open PEqualNP.BranchingProgram PEqualNP.Library.Helpers.ReplayBP\n\n"
            f"theorem PEqualNP.Outside.{module} : {st} :=\n"
            f"  hasBPSize_of_colReplay {lean_prog(prog)} (by decide +kernel)\n")

if __name__ == "__main__":
    if sys.argv[1] == "--table":
        n, T, s = int(sys.argv[2]), int(sys.argv[3], 0), int(sys.argv[4])
        prog = solve(n, T, s); print(len(prog), lean_prog(prog)); sys.exit(0 if len(prog) <= s else 2)
    stmt = open(sys.argv[1]).read().strip()
    n, T, s = parse_stmt(stmt)
    prog = solve(n, T, s, [first_order(stmt, n)])
    if len(prog) > s:
        print("NONE best OBDD", len(prog), "> s", s); sys.exit(2)
    open(sys.argv[3], "w").write(emit(stmt, sys.argv[2], prog))
    print("OK", len(prog), "states, s =", s, sys.argv[3])
