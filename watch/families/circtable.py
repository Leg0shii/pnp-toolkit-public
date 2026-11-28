"""circtable: table instances (whole tables of one statement shape with different numbers).

Families (statement regex -> proof):
  rep_neg55  ¬ RepSizeAtMost (5-by-5 mask) 10       -> tb-16's accepted argument (L-meta-9195, as merged in
             (bare or bracketed "¬ (...)")              L-meta-9460), only the mask and its point lists swapped;
                                                       more than 16 zero-points: live-set proof L-meta-9181, data swapped
  rep_wit    RepSizeAtMost (n-by-m mask) s          -> SAT search for a monotone circuit, witness file (L-meta-9289 shape)
  circ_wit   HasCircuitSize n f s (f from a small    -> SAT search for an AND/OR/NOT circuit, witness file (L-meta-9921 shape)
             grammar: x i, &&, ||, !, decide, count true, toNat, + * % = ≤)
Files are handed on at once (submit-first rule); TABLE_COMPILE=1 compiles them first.
A false side of a table pair simply finds no circuit (SAT budget) or fails to compile: NOGEN."""
import os, re, sys, json, subprocess, tempfile, shutil, itertools, time

NAME = "circtable"
TRUSTED = True
BACKGROUND = True     # slow (SAT): watch.py runs generate() in watch/bggen.py, the round only submits
DESC = ("Table instance: the data was found by a SAT search or swapped into an accepted proof of the same table "
        "(credited in the file).")
TK = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(TK, "table"))
LEAN_DIR = os.environ.get("PNP_LEAN_DIR", "/home/pnp/pequalnp-proofs/lean")
CAP = int(os.environ.get("TABLE_COMPILE_CAP", "600"))
SAT_SECONDS = int(os.environ.get("TABLE_SAT_SECONDS", "15"))
# A step is tried ONCE (no retries): a round must never wait on SAT work it already did (submit-first rule).
_TRIED = os.path.join(os.environ.get("WATCH_HOME", os.path.expanduser("~/pnp-desk/watch")), "circtable_tried.json")


def _tried():
    try:
        return set(json.load(open(_TRIED)))
    except Exception:
        return set()


def _mark(gid):
    t = _tried(); t.add(gid)
    try:
        with open(_TRIED + ".tmp", "w") as f:
            json.dump(sorted(t), f)
        os.replace(_TRIED + ".tmp", _TRIED)
    except Exception:
        pass

# The desk posts the lower side both as "¬ P ..." and as "¬ (P ...)" (found-1 Table 1a batches since L-meta-10084).
R_NEG55 = re.compile(r"^¬ (?:PEqualNP\.Represents\.RepSizeAtMost \(fun u v : Fin 5 => \((\d+) : ℕ\)\.testBit \(5 \* u\.val \+ v\.val\)\) 10|\(PEqualNP\.Represents\.RepSizeAtMost \(fun u v : Fin 5 => \((\d+) : ℕ\)\.testBit \(5 \* u\.val \+ v\.val\)\) 10\))$")
R_REP = re.compile(r"^PEqualNP\.Represents\.RepSizeAtMost \(fun u v : Fin (\d+) => \((\d+) : ℕ\)\.testBit \((\d+) \* u\.val \+ v\.val\)\) (\d+)$")
R_CIRC = re.compile(r"^PEqualNP\.MetaComplexity\.HasCircuitSize (\d+) \(fun x : Fin (\d+) → Bool => (.*)\) (\d+)$", re.S)


def _kind(g):
    s = (g.get("statement") or "").strip()
    if R_NEG55.match(s):
        return "rep_neg55"
    m = R_REP.match(s)
    if m and m.group(1) == m.group(3) and int(m.group(1)) <= 8 and int(m.group(4)) <= 16:
        return "rep_wit"
    m = R_CIRC.match(s)
    if m and m.group(1) == m.group(2) and int(m.group(1)) <= 16 and int(m.group(4)) <= 40 and _fun(m.group(3), int(m.group(1))):
        return "circ_wit"
    return None


def match(g):
    return _kind(g) is not None and g["id"] not in _tried()


# --- f from the statement: a small, closed translation to Python (refuse anything else) ---
_TOK = re.compile(r"\s*(x \d+|\(List\.ofFn x\)\.count true|decide|&&|\|\||!|\.toNat|\d+|≤|≥|≠|=|<|>|\+|\*|%|\(|\))")

def _fun(src, n):
    out, i = [], 0
    while i < len(src):
        m = _TOK.match(src, i)
        if not m:
            return None
        t = m.group(1); i = m.end()
        if t.startswith("x "):
            k = int(t[2:])
            if k >= n: return None
            out.append(f"x[{k}]")
        elif t.startswith("(List.ofFn"): out.append("sum(x)")
        elif t == "decide": out.append("")
        elif t == "&&": out.append(" and ")
        elif t == "||": out.append(" or ")
        elif t == "!": out.append(" not ")
        elif t == ".toNat": out.append("*1")
        elif t == "≤": out.append("<=")
        elif t == "≥": out.append(">=")
        elif t == "≠": out.append("!=")
        elif t == "=": out.append("==")
        else: out.append(f" {t} ")
    code = "".join(out)
    try:
        f = eval("lambda x: bool(" + code + ")", {"__builtins__": {"sum": sum, "bool": bool}})
        f((False,) * n)
        return f
    except Exception:
        return None


def _lean(path, timeout):
    lim = os.environ.get("PRE_LCAP", "6")
    r = subprocess.run([os.path.join(TK, "lcap.sh"), lim, "nice", "-n", "5", "lake", "env", "lean", path],
                       cwd=LEAN_DIR, capture_output=True, text=True, timeout=timeout)
    out = r.stdout + r.stderr
    ax = re.findall(r"depends on axioms: \[([^\]]*)\]", out)
    axok = "does not depend on any axioms" in out or (
        ax and set(a.strip() for a in ax[-1].split(",")) <= {"propext", "Classical.choice", "Quot.sound"})
    return r.returncode == 0 and "error" not in out and "sorry" not in out and bool(axok)


def _compile(module, text):
    d = tempfile.mkdtemp(prefix="tbl-")
    try:
        p = os.path.join(d, "T.lean")
        with open(p, "w") as f:
            f.write(text + f"\n\n#print axioms {module}\n")
        return _lean(p, CAP)
    except subprocess.TimeoutExpired:
        return False
    finally:
        shutil.rmtree(d, ignore_errors=True)


def build(g):
    """The proof text for step g, or None."""
    import emit
    s = g["statement"].strip(); mod = g["module"]
    imps = g["imports"] if isinstance(g["imports"], list) else json.loads(str(g["imports"]).replace("'", '"'))
    k = _kind(g)
    if k == "rep_neg55":
        mn = R_NEG55.match(s); mask = int(mn.group(1) or mn.group(2))
        if mask == 0 or mask == (1 << 25) - 1:
            return None
        if 25 - bin(mask).count("1") > 16:     # tb-16 template takes at most 16 zero-points: live-set shape (L-meta-9181)
            tp = os.path.join(TK, "table", "templates", "rep55_live_L_meta_9181.lean")
            gen, old = "gen_rep55_live.py", "L_meta_9181"
        else:
            tp = os.path.join(TK, "table", "templates", "rep55_neg_L_meta_9460.lean")
            gen, old = "gen_rep55_neg.py", "L_meta_9460"
        r = subprocess.run([sys.executable, os.path.join(TK, "table", gen), tp, old,
                            str(mask), mod.split(".")[-1]], capture_output=True, text=True)
        txt = r.stdout if r.returncode == 0 else None
        if txt:
            for m in imps:      # the step's own imports must be present
                if not re.search(rf"^import {re.escape(m)}\s*$", txt, re.M):
                    txt = f"import {m}\n" + txt
        return txt
    if k == "rep_wit":
        import repsat
        m = R_REP.match(s); n = int(m.group(1)); mask = int(m.group(2)); sz = int(m.group(4))
        r = repsat.solve(n, n, mask, sz, SAT_SECONDS)
        if not r or r == "TIMEOUT" or not repsat.check(n, n, mask, *r):
            return None
        gates, out = r
        return emit.rep_size(mod, s, imps, gates, out)
    if k == "circ_wit":
        import circsat
        m = R_CIRC.match(s); n = int(m.group(1)); sz = int(m.group(4)); f = _fun(m.group(3), n)
        allx = list(itertools.product([False, True], repeat=n))
        mono = all(not f(x) or f(tuple(True if i == j else x[i] for i in range(n))) for x in allx for j in range(n))
        tries = []
        if mono:     # monotone f: right on minimal true and maximal false points suffices for AND/OR circuits
            minT = [x for x in allx if f(x) and not any(f(tuple(False if i == j else x[i] for i in range(n))) for j in range(n) if x[j])]
            maxF = [x for x in allx if not f(x) and not any(not f(tuple(True if i == j else x[i] for i in range(n))) for j in range(n) if not x[j])]
            tries.append(([(x, True) for x in minT] + [(x, False) for x in maxF], False))
        if n <= 10:
            tries.append(([(x, f(x)) for x in allx], True))
        for rows, allow_not in tries:
            if len(rows) > 3000:
                continue
            gates = circsat.find_timed(n, rows, sz, allow_not=allow_not, seconds=SAT_SECONDS)
            if isinstance(gates, list) and circsat.full_check(n, f, gates):
                return emit.has_circuit_size(mod, s, imps, gates, n + len(gates) - 1)
        return None
    return None


def generate(g, out):
    """Rule: submit at once. Witnesses are already checked on every input in Python and the template
    only swaps data, so the Lean compile is skipped unless TABLE_COMPILE=1; CI judges, fixes go to the same PR."""
    _mark(g["id"])
    txt = build(g)
    if not txt or (os.environ.get("TABLE_COMPILE") == "1" and not _compile(g["module"], txt)):
        return False
    with open(out, "w") as f:
        f.write(txt if txt.endswith("\n") else txt + "\n")
    return True
