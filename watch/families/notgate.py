"""notgate: "At fan-in two, one NOT gate saves nothing on edges ..." (7-vertex graphs, template
direction4-one-not-replace-7c). Positive sides only; "It is false that: ..." sides are never matched.

Proof shapes (accepted files on other graphs, only the graph data swapped; credited in the file):
  u4  k-sandhu's L-meta-10886 shape (21 merged copies): the graph has a 4-clique C; the three other vertices are
      fixed to false one at a time (each still has an edge, so each costs a binary gate), the clique left over needs
      7 binary gates (U4), the NOT gate costs one more: every circuit with a NOT has >= 11 gates. A monotone
      AND/OR circuit of <= 11 gates (SAT) finishes the proof.
  livewire  every other graph: worker 8's regeneration of the merged L-meta-10856 live-wire search
      (table/notgate_pre/gen.py with the pre-solved cache cache/notgate/, seconds on a cache hit, minutes otherwise; 'no plan' for graphs it cannot cover, e.g. disjoint K4+K3).
A graph that fits no shape returns False (NOGEN); the step is tried once.
Self-test: python3 watch/families/notgate.py gaps.json [N]  (generates, checks every decide fact in Python)."""
import itertools, json, os, re, sys

NAME = "notgate"
TRUSTED = True
BACKGROUND = True     # SAT search: watch.py runs generate() in watch/bggen.py, the round only submits
DESC = ("One-NOT 7-vertex step: an accepted argument for the same statement on another graph (k-sandhu's "
        "L-meta-10886 clique elimination, or the live-wire search of L-meta-10856) with the graph data regenerated "
        "(credited in the file).")
TK = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(TK, "table"))
TPL = os.path.join(TK, "table", "templates", "notgate")
MAXB = 524288
_TRIED = os.path.join(os.environ.get("WATCH_HOME", os.path.expanduser("~/pnp-desk/watch")), "notgate_tried.json")

TITLE = "At fan-in two, one NOT gate saves nothing on edges"
R_STMT = re.compile(r"^∀ \(gates : List PEqualNP\.CircuitLowerBounds\.Gate\) \(o : ℕ\), .*GateOp\.not\) ∧ g\.inputs\.length ≤ 2\) → "
                    r"\(∀ i j : Fin gates\.length, .*\(∀ x : Fin 7 → Bool, PEqualNP\.CircuitLowerBounds\.Circuit\.eval ⟨gates, o⟩ "
                    r"\(List\.ofFn x\) = decide \(∃ i < \(\[([0-9, ]*)\] : List ℕ\)", re.S)


PRE = os.path.join(TK, "cache", "notgate")


def cache_version():   # not named version(): watch.py takes the first family with version() for preproof retries
    """Pre-solved cache size: a step tried under an older cache is tried again once the cache grows."""
    try:
        return str(len(os.listdir(PRE)))
    except OSError:
        return "0"


def _tried():
    """{step id: cache version it was tried under}; an old list file counts as version '?'."""
    try:
        t = json.load(open(_TRIED))
        return t if isinstance(t, dict) else {k: "?" for k in t}
    except Exception:
        return {}


def _mark(gid):
    t = _tried(); t[gid] = cache_version()
    try:
        os.makedirs(os.path.dirname(_TRIED), exist_ok=True)
        with open(_TRIED + ".tmp", "w") as f:
            json.dump(t, f)
        os.replace(_TRIED + ".tmp", _TRIED)
    except Exception:
        pass


def _edges(g):
    """Edge list (as written in the statement) of a positive one-NOT step, else None."""
    t = (g.get("title") or "")
    s = (g.get("statement") or "").strip()
    if not t.startswith(TITLE) or s.startswith("¬") or "Fin 7 → Bool" not in s:   # 8-vertex graphs: NOGEN
        return None
    m = R_STMT.match(s)
    if not m or not m.group(1).strip():
        return None
    L = [int(v) for v in m.group(1).split(", ")]
    if len(L) % 2 or any(v > 6 for v in L):
        return None
    E = [(L[2 * i], L[2 * i + 1]) for i in range(len(L) // 2)]
    # the statement repeats the list 6 times: all copies must be this list
    if s.count("([" + m.group(1) + "] : List ℕ)") != 6:
        return None
    return m.group(1), E


def match(g):
    return _tried().get(g.get("id")) != cache_version() and _edges(g) is not None


# ---------- truth tables (graphTable a x = a.testBit (tableIndex x), tableIndex x = sum 2^i [x i]) ----------
X = list(range(128))


def fval(E, x):
    return any((x >> a) & 1 and (x >> b) & 1 for a, b in E)


def table(f):
    return sum(1 << x for x in X if f(x))


def rst(T, p):
    """rst p F = fun x => F (update x p false)"""
    return sum(1 << x for x in X if (T >> (x & ~(1 << p))) & 1)


# ---------- monotone witness: biclique covers with shared OR trees (fast), SAT as fallback ----------
WIDTH = 12

def bicliques(E):
    S = set(map(frozenset, E))
    V = sorted({v for e in E for v in e})
    out = []
    for assign in itertools.product((0, 1, 2), repeat=len(V)):
        A = frozenset(v for v, a in zip(V, assign) if a == 1)
        B = frozenset(v for v, a in zip(V, assign) if a == 2)
        if not A or not B or min(A) > min(B):
            continue
        if all(frozenset((a, b)) in S for a in A for b in B):
            out.append((A, B))
    return out

def or_cost(sets):
    """greedy ensemble computation: build every set (size>=2) by unions; returns (cost, plan) where plan is a list of
    (newset, left, right) in build order; singletons are inputs."""
    built = {}
    plan = []
    def have(s):
        return len(s) == 1 or s in built
    todo = sorted(set(s for s in sets if len(s) >= 2), key=len)
    for S in todo:
        if have(S):
            continue
        # cover S greedily by largest built subsets
        cur = None
        rem = set(S)
        pieces = []
        cands = sorted([b for b in built if b <= S], key=len, reverse=True)
        for b in cands:
            if b & rem and (len(b & rem) >= 2 or True):
                if not (b - S):
                    pieces.append(b); rem -= b
            if not rem:
                break
        pieces += [frozenset([v]) for v in sorted(rem)]
        # merge pieces: smallest first
        acc = pieces[0]
        for p in pieces[1:]:
            new = acc | p
            if new not in built:
                built[new] = (acc, p); plan.append((new, acc, p))
            acc = new
    return len(plan), plan

def best_cover(E, limit=11, seconds=20):
    """search biclique covers of E for a circuit of <= limit gates; returns (gates, bicliques, orplan) or [cost>limit,None,None]."""
    import time
    t_end = time.time() + seconds
    E = [frozenset(e) for e in E]
    B = bicliques([tuple(e) for e in E])
    edges_of = {b: frozenset(frozenset((a, c)) for a in b[0] for c in b[1]) for b in B}
    best = [99, None, None]
    memo = {}
    class Done(Exception):
        pass
    def cost(chosen):
        key = frozenset(s for ab in chosen for s in ab if len(s) >= 2)
        if key not in memo:
            c, plan = or_cost(key)
            if c + 2 * len(chosen) - 1 > limit and c + 2 * len(chosen) - 1 <= limit + 2:
                c, plan = or_cost_exact(key, node_budget=20000)
            memo[key] = (c, plan)
        c, plan = memo[key]
        return c + 2 * len(chosen) - 1, plan
    def dfs(chosen, covered):
        if time.time() > t_end:
            raise Done
        if 2 * len(chosen) - 1 > limit:
            return
        unc = [e for e in E if e not in covered]
        if not unc:
            c, plan = cost(chosen)
            if c < best[0]:
                best[:] = [c, list(chosen), plan]
                if c <= limit:
                    raise Done
            return
        opts = None
        for e in unc:
            o = [b for b in B if e in edges_of[b]]
            if opts is None or len(o) < len(opts):
                opts = o
        opts.sort(key=lambda b: -len(edges_of[b] - covered))
        for b in opts[:WIDTH]:
            dfs(chosen + [b], covered | edges_of[b])
    try:
        dfs([], frozenset())
    except Done:
        pass
    return best

def circuit(n, chosen, plan):
    """gates [(op,[a,b])] with output last."""
    gates = []
    wire = {frozenset([v]): v for v in range(n)}
    def w(s):
        return wire[s]
    for new, l, r in plan:
        gates.append(("or", sorted([w(l), w(r)]))); wire[new] = n + len(gates) - 1
    ands = []
    for A, Bb in chosen:
        gates.append(("and", sorted([w(A), w(Bb)]))); ands.append(n + len(gates) - 1)
    acc = ands[0]
    for a in ands[1:]:
        gates.append(("or", sorted([acc, a]))); acc = n + len(gates) - 1
    return gates

def or_cost_exact(sets, cap=10, node_budget=200000):
    """minimum number of binary unions building every target set (size>=2) from singletons; (cost, plan) or greedy."""
    targets = frozenset(s for s in sets if len(s) >= 2)
    if not targets:
        return 0, []
    g = or_cost(targets)
    if g[0] <= len(targets):
        return g
    nodes = [0]
    def useful(s):
        return any(s <= t for t in targets)
    def dfs(built, plan, depth):
        nodes[0] += 1
        if nodes[0] > node_budget:
            raise TimeoutError
        left = [t for t in targets if t not in built]
        if not left:
            return plan
        if len(plan) + len(left) > depth:
            return None
        avail = [frozenset([v]) for v in set().union(*targets)] + list(built)
        cands = set()
        for i in range(len(avail)):
            for j in range(i + 1, len(avail)):
                u = avail[i] | avail[j]
                if u != avail[i] and u != avail[j] and u not in built and useful(u) and len(u) >= 2:
                    cands.add((u, avail[i], avail[j]))
        # targets first
        for u, a, b in sorted(cands, key=lambda c: (c[0] not in targets, -len(c[0]))):
            r = dfs(built | {u}, plan + [(u, a, b)], depth)
            if r is not None:
                return r
        return None
    try:
        for depth in range(len(targets), g[0]):
            nodes[0] = 0
            r = dfs(frozenset(), [], depth)
            if r is not None:
                return len(r), r
    except TimeoutError:
        pass
    return g


def mono_witness(E, s, seconds=60):
    """AND/OR fan-in-2 circuit with at most s gates for the graph function, output = last gate, or None."""
    c, ch, plan = best_cover(E, limit=s, seconds=min(seconds, 30))
    if ch and c <= s:
        W = circuit(7, ch, plan)
        if len(W) <= s and all(mono_eval(W, x) == fval(E, x) for x in X):
            return W
    if os.environ.get("NOTGATE_SAT", "0") != "1":     # SAT at 11 gates rarely finishes in a minute
        return None
    import circsat
    f = lambda x: fval(E, x)
    rows = []
    for x in X:           # minimal true points and maximal false points decide a monotone circuit
        v = f(x)
        bits = [(x >> i) & 1 for i in range(7)]
        if v and all(not f(x & ~(1 << i)) for i in range(7) if bits[i]):
            rows.append((tuple(bool(b) for b in bits), True))
        if not v and all(f(x | (1 << i)) for i in range(7) if not bits[i]):
            rows.append((tuple(bool(b) for b in bits), False))
    for k in (s,):        # unused gates are allowed, so one search at the bound finds any circuit <= s
        r = circsat.find_timed(7, rows, k, allow_not=False, seconds=seconds)
        if r == "TIMEOUT":
            return None
        if r:
            if all(circsat.evalc(7, r, tuple(bool((x >> i) & 1) for i in range(7))) == f(x) for x in X):
                return r
            return None
    return None


def mono_eval(gates, x):
    w = [bool((x >> i) & 1) for i in range(7)]
    for op, ins in gates:
        v = [w[i] for i in ins]
        w.append(all(v) if op == "and" else any(v))
    return w[-1]


# ---------- shape u4 ----------
def plan_u4(E):
    """(core, order) with core a 4-clique and order the other 3 vertices, each with an edge to a later/core vertex."""
    S = set(map(frozenset, E))
    for C in itertools.combinations(range(7), 4):
        if not all(frozenset(p) in S for p in itertools.combinations(C, 2)):
            continue
        rest = [v for v in range(7) if v not in C]
        for order in itertools.permutations(rest):
            ok = True
            for i, p in enumerate(order):
                alive = [v for v in range(7) if v not in order[:i + 1]]
                if not any(frozenset((p, q)) in S for q in alive):
                    ok = False; break
            if ok:
                return list(C), list(order)
    return None


def emit_u4(gid, stmt, lst, E, C, order, W):
    mod = gid.replace("-", "_")
    S = set(map(frozenset, E))
    T0 = table(lambda x: fval(E, x))
    c0, c1 = C[0], C[1]
    nz = (1 << c0) | (1 << c1)              # an edge inside the clique: never removed, keeps every table nonzero
    gt = lambda T: f"(graphTable {T})"
    univ = "(Finset.univ : Finset (Fin 7))"
    out = []
    out.append(f"""theorem lower_with_not (gates : List Gate) (o : ℕ) (legal : GOK gates)
    (hnot : ∃ g ∈ gates, g.op = GateOp.not)
    (comp : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = {gt(T0)} x) :
    11 ≤ gates.length := by
  have hg : (wiresF gates (List.ofFn var)).getD o zF = {gt(T0)} := by
    funext x
    rw [← comp x, ← getD_map_x, ← wires_eq]
    simp only [Circuit.eval, Circuit.wires, List.map_ofFn]
    rfl
  have start := trans_binary gates (List.ofFn var) (sourceVars Finset.univ) legal (by
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hw
    exact Or.inr ⟨i, Finset.mem_univ i, ori_zp rfl⟩) o
  rw [hg, ori_zp (by decide : {gt(T0)} (fun _ => false) = false)] at start
  rcases start with e | base
  · have c := congrFun e (assignment {nz})
    exact False.elim ((by decide : {gt(T0)} (assignment {nz}) ≠ false) c)""")
    T = T0; fs = univ; prev = "base"; cnt = "(countBinary gates)"
    removed = []
    for i, p in enumerate(order, 1):
        alive = [v for v in range(7) if v not in removed and v != p]
        q = next(q for q in alive if frozenset((p, q)) in S)
        a = (1 << p) | (1 << q)
        T1 = rst(T, p)
        out.append(f"""  obtain ⟨t{i}, pay{i}, h{i}⟩ := remove_var {gt(T)} {p} {fs}
    {cnt} ⟨assignment {a}, by decide⟩ (by
      intro h
      have c := congrFun h (assignment {nz})
      exact (by decide : rst {p} {gt(T)} (assignment {nz}) ≠ false) c) {prev}
  have eq{i} : rst {p} {gt(T)} = {gt(T1)} := equalSeven (by decide)
  rw [eq{i}] at h{i}""")
        removed.append(p)
        fs = f"({fs}.erase {p})" if i < 3 else f"{fs}.erase {p}"
        prev = f"h{i}"; cnt = f"(t{i})"; T = T1
    fs3 = f"({fs})"
    out.append(f"""  let core : Fin 4 → Fin 7 := ![{", ".join(map(str, C))}]
  have injective : Function.Injective core := by decide +kernel
  have single : ∀ i, {gt(T)} (singleInput (core i)) = false := by decide +kernel
  have pair : ∀ i j, i ≠ j → {gt(T)} (pairInput (core i) (core j)) = true := by decide +kernel
  have sources : ∀ w, sourceVars {fs3} w → ∃ j, w = var (core j) := by
    rintro w ⟨i, hi, rfl⟩
    have covered : ∀ i ∈ {fs3}, ∃ j, core j = i := by decide +kernel
    obtain ⟨j, rfl⟩ := covered i hi
    exact ⟨j, rfl⟩
  have mapped := UC_monoS gF (fun _ => True) t3 _ _ _ sources h3
  have extra := countBinary_lt gates hnot
  by_contra! small
  exact U4 core injective {gt(T)} single pair (UC_le (by omega) mapped)
""")
    return "\n".join(out) + "\n" + tail(mod, stmt, lst, E, T0, W, 11)


def tail(mod, stmt, lst, E, T0, W, bound):
    Es = sorted(tuple(sorted(e)) for e in set(map(lambda e: tuple(sorted(e)), E)))
    graph = " || ".join(f"(x {a} && x {b})" for a, b in Es)
    wit = ", ".join(f"⟨.{op}, [{ins[0]}, {ins[1]}]⟩" for op, ins in W)
    n = len(W)
    rc = " | ".join(["rfl"] * n)
    L = f"([{lst}] : List ℕ)"
    gc = (f"∀ x : Fin 7 → Bool, graph x = decide (∃ i < {L}.length / 2, (List.ofFn x).getD ({L}.getD (2 * i) 0) false = true "
          f"∧ (List.ofFn x).getD ({L}.getD (2 * i + 1) 0) false = true)")
    return f"""def graph (x : Fin 7 → Bool) : Bool := {graph}

def witness : List Gate := [{wit}]

theorem witnessBasis : ∀ g ∈ witness,
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with {rc} <;> simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem witnessCorrect : ∀ x : Fin 7 → Bool,
    Circuit.eval ⟨witness, {7 + n - 1}⟩ (List.ofFn x) = graph x := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem graph_correct : {gc} := by
  decide +kernel

end PEqualNP.Outside.{mod}

open PEqualNP.Outside.{mod} PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem PEqualNP.Outside.{mod} :
{stmt} := by
  intro gates o legal _oneNot computes
  by_cases hnot : ∃ g ∈ gates, g.op = GateOp.not
  · have comp : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gates, o⟩ (List.ofFn x) = graph x :=
      fun x => (computes x).trans (graph_correct x).symm
    have eq : graph = (graphTable {T0}) := equalSeven (by decide)
    have large := lower_with_not gates o legal hnot (fun x => (comp x).trans (congrFun eq x))
    have hw : witness.length = {n} := rfl
    exact ⟨witness, {7 + n - 1}, witnessBasis, by omega, fun x => (witnessCorrect x).trans (graph_correct x)⟩
  · refine ⟨gates, o, ?_, le_rfl, computes⟩
    intro g hg
    obtain ⟨ops, hlen⟩ := legal g hg
    refine ⟨?_, hlen⟩
    rcases ops with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hnot ⟨g, hg, h⟩)
"""


CREDIT_U4 = ("-- One NOT gate costs a gate; the binary gates form a circuit over AND-type gates with free negation.\n"
             "-- That translation, the gate elimination by fixing inputs to false and the four-vertex clique base are\n"
             "-- copied from the checked L-meta-10886 (k-sandhu), which credits gate elimination from L-meta-9532 and\n"
             "-- L-meta-927 and input relabeling from L-meta-1737. Only the graph, the elimination order and the\n"
             "-- monotone witness circuit are new.\n")


def build(g):
    """(text, shape) or (None, reason)."""
    pe = _edges(g)
    if pe is None:
        return None, "not a positive one-NOT step"
    lst, E = pe
    stmt = g["statement"].strip()
    gid = g["id"]
    mod = gid.replace("-", "_")
    plan = plan_u4(E)
    if plan:
        C, order = plan
        W = mono_witness(E, 11, seconds=int(os.environ.get("NOTGATE_SAT_SECONDS", "60")))
        if W:
            pre = open(os.path.join(TPL, "u4_prefix.lean")).read().replace("@@MOD@@", mod)
            pre = pre.replace("import PEqualNP.Defs\n\n", "import PEqualNP.Defs\n\n" + CREDIT_U4, 1)
            return pre + "\n" + emit_u4(gid, stmt, lst, E, C, order, W), "u4"
    return live_wire(g)


def live_wire(g):
    """Fallback for every other graph: worker 8's regeneration of the merged L-meta-10856 live-wire search
    (table/notgate_pre/gen.py). It first looks the graph up in the pre-solved cache cache/notgate/ by canonical
    form (any relabelling), so a cached graph takes seconds; otherwise it solves (minutes) and exits non-zero with
    'no plan' when it cannot cover the graph."""
    import subprocess, tempfile
    d = tempfile.mkdtemp(prefix="notgate_")
    gp, op = os.path.join(d, "gaps.json"), os.path.join(d, "out.lean")
    with open(gp, "w") as f:
        json.dump({"gaps": [g]}, f)
    try:
        r = subprocess.run([sys.executable, os.path.join(TK, "table", "notgate_pre", "gen.py"), g["id"], op],
                           env=dict(os.environ, GAPS=gp, PRESOLVED=PRE), capture_output=True, text=True,
                           timeout=int(os.environ.get("NOTGATE_LW_SECONDS", "1200")))
    except subprocess.TimeoutExpired:
        return None, "live-wire: timeout"
    if r.returncode or not os.path.exists(op):
        return None, "live-wire: " + ((r.stderr or r.stdout).strip().splitlines() or ["failed"])[-1][:150]
    return open(op).read(), "livewire"


def selfcheck(g, text):
    """Python re-check of the graph-specific facts the Lean file decides."""
    lst, E = _edges(g)
    f = lambda x: fval(E, x)
    # witness
    m = re.search(r"def witness : List Gate := \[(.*)\]", text)
    W = [(op, [int(a), int(b)]) for op, a, b in re.findall(r"⟨\.(and|or), \[(\d+), (\d+)\]⟩", m.group(1))]
    assert all(mono_eval(W, x) == f(x) for x in X), "witness wrong"
    assert all(max(ins) < 7 + i for i, (_, ins) in enumerate(W)), "witness forward wire"
    # every equation / inequality on graphTable
    for p, a, b in re.findall(r"have eq\d : rst (\d) \(graphTable (\d+)\) = \(graphTable (\d+)\)", text):
        assert rst(int(a), int(p)) == int(b), "rst table"
    T0 = int(re.search(r"have eq : graph = \(graphTable (\d+)\)", text).group(1))
    assert T0 == table(f)
    hd = re.findall(r"remove_var \(graphTable (\d+)\) (\d) [^\n]*\n[^\n]*⟨assignment (\d+), by decide⟩", text)
    assert len(hd) == 3, "three eliminations"
    for T, p, a in hd:
        T, p, a = int(T), int(p), int(a)
        assert ((rst(T, p) >> a) & 1) != ((T >> a) & 1), "hd witness"
    for p, T, a in re.findall(r"rst (\d) \(graphTable (\d+)\) \(assignment (\d+)\) ≠ false", text):
        assert (rst(int(T), int(p)) >> int(a)) & 1, "hn witness"
    Tf = int(re.search(r"have single : ∀ i, \(graphTable (\d+)\)", text).group(1))
    C = [int(v) for v in re.search(r"let core : Fin 4 → Fin 7 := !\[([0-9, ]+)\]", text).group(1).split(", ")]
    assert len(set(C)) == 4
    assert all(not (Tf >> (1 << c)) & 1 for c in C)
    assert all((Tf >> ((1 << a) | (1 << b))) & 1 for a, b in itertools.combinations(C, 2))
    return True


def generate(g, out):
    _mark(g["id"])
    try:
        txt, why = build(g)
    except Exception as e:
        print("notgate: build failed", g.get("id"), repr(e)[:200], file=sys.stderr)
        return False
    if not txt:
        print("notgate: NOGEN", g.get("id"), why, file=sys.stderr)
        return False
    if len(txt.encode()) > MAXB:
        return False
    try:
        if why == "u4":
            selfcheck(g, txt)
    except AssertionError as e:
        print("notgate: selfcheck failed", g.get("id"), e, file=sys.stderr)
        return False
    with open(out, "w") as f:
        f.write(txt)
    return out


if __name__ == "__main__":
    import time, collections
    gj = json.load(open(sys.argv[1]))
    lim = int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 9
    od = sys.argv[3] if len(sys.argv) > 3 else "/tmp/notgate_out"
    os.makedirs(od, exist_ok=True)
    stats = collections.Counter()
    for g in gj["gaps"]:
        if _edges(g) is None:
            continue
        if lim <= 0:
            break
        lim -= 1
        t0 = time.time()
        txt, why = build(g)
        if txt:
            if why == "u4":
                selfcheck(g, txt)
            p = os.path.join(od, g["id"].replace("-", "_") + ".lean")
            open(p, "w").write(txt)
            why = "ok " + why
        stats[why] += 1
        print(g["id"], why, f"{time.time() - t0:.1f}s", flush=True)
    print(dict(stats))
