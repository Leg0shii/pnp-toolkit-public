"""sixinput: "Table 2: six-input monotone f ...: every fan-in-two AND/OR/NOT circuit has an AND/OR one no larger".
Statement shape (title not needed, so later table waves with another title match too):
  ∀ s, HasCircuitSize 6 (fun x => Nat.testBit (T) (∑ i : Fin 6, ...)) s → ∃ C, Monotone2 C ∧ C.size ≤ s ∧ C computes f
Proof (table/sixinput/gen6.py, worker 7/8): a circuit without NOT is already AND/OR. With a NOT, that gate costs 1
and the live-wire atlas search of the merged L_meta_10856 (Apache-2.0, credited in the file; free negation, inputs
fixed to constants lifted) bounds the binary gates by L, so the circuit has >= L+1 gates; an AND/OR circuit of L+1
gates (SAT, circsat2, or team witness6.json) finishes. Negative sides ("False: ...", "¬ ...") never match.
A step is tried once. Self-test: python3 watch/families/sixinput.py gaps.json [N] [outdir]."""
import json, os, re, subprocess, sys, tempfile

NAME = "sixinput"
TRUSTED = True
BACKGROUND = True        # minutes (atlas search + SAT): watch.py runs generate() in watch/bggen.py
TIMEOUT = int(os.environ.get("SIX_SECONDS", "1500"))
MEM_GB = 3
DESC = ("Six-input table step: the live-wire lower-bound search of the merged L-meta-10856 (credited in the file) "
        "regenerated for this function, plus an AND/OR circuit of the matching size found by SAT.")
TK = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
GEN6 = os.path.join(TK, "table", "sixinput", "gen6.py")
MAXB = 524288
_TRIED = os.path.join(os.environ.get("WATCH_HOME", os.path.expanduser("~/pnp-desk/watch")), "sixinput_tried.json")

_F = r"Nat\.testBit \(([0-9 *+^]+)\) \(∑ i : Fin 6, if x i then 2 \^ \(i : ℕ\) else 0\)"
R_STMT = re.compile(r"^∀ s : ℕ, PEqualNP\.MetaComplexity\.HasCircuitSize 6 \(fun x : Fin 6 → Bool => " + _F +
                    r"\) s → ∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.Monotone2 C ∧ "
                    r"C\.size ≤ s ∧ ∀ x : Fin 6 → Bool, C\.eval \(List\.ofFn x\) = " + _F + r"$", re.S)


def _tried():
    try:
        return set(json.load(open(_TRIED)))
    except Exception:
        return set()


def _mark(gid):
    t = _tried(); t.add(gid)
    try:
        os.makedirs(os.path.dirname(_TRIED), exist_ok=True)
        with open(_TRIED + ".tmp", "w") as f:
            json.dump(sorted(t), f)
        os.replace(_TRIED + ".tmp", _TRIED)
    except Exception:
        pass


def table(g):
    """The 64-bit truth table if g is a positive six-input monotone-table step, else None."""
    if (g.get("title") or "").startswith("False"):
        return None
    m = R_STMT.match((g.get("statement") or "").strip())
    if not m or m.group(1).strip() != m.group(2).strip():
        return None
    try:
        t = eval(m.group(1).replace("^", "**"), {"__builtins__": {}})
    except Exception:
        return None
    if not (0 <= t < 1 << 64):
        return None
    # monotone f only (otherwise no AND/OR circuit exists and the step is the false side)
    for x in range(64):
        if t >> x & 1 and any(not (t >> (x | 1 << i) & 1) for i in range(6)):
            return None
    return t


def match(g):
    return g.get("id") not in _tried() and table(g) is not None


def _mono_eval(W, x):
    w = [bool(x >> i & 1) for i in range(6)]
    for op, a, b in W:
        w.append((w[a] and w[b]) if op == "and" else (w[a] or w[b]))
    return w[-1]


def selfcheck(g, text):
    """Python re-check of the facts the file decides that are cheap to see: the AND/OR witness computes f."""
    t = table(g)
    m = re.search(r"def mono : List Gate := \[(.*)\]", text)
    assert m, "no witness"
    W = [(op, int(a), int(b)) for op, a, b in re.findall(r"⟨\.(and|or),\[(\d+),(\d+)\]⟩", m.group(1))]
    assert W and all(max(a, b) < 6 + i for i, (_, a, b) in enumerate(W)), "witness forward wire"
    assert all(_mono_eval(W, x) == bool(t >> x & 1) for x in range(64)), "witness wrong"
    assert g["module"].split(".")[-1] in text and g["statement"].strip() in text, "statement/module"
    return True


def build(g, out, timeout=TIMEOUT):
    """(path, why): runs gen6 in its own process (its search has module-level state)."""
    d = tempfile.mkdtemp(prefix="six_")
    gp = os.path.join(d, "gaps.json")
    with open(gp, "w") as f:
        json.dump({"gaps": [g]}, f)
    try:
        r = subprocess.run([sys.executable, GEN6, g["id"], out], env=dict(os.environ, GAPS=gp, TK=TK),
                           capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return None, "timeout"
    if r.returncode or not os.path.exists(out):
        return None, ((r.stderr or r.stdout).strip().splitlines() or ["failed"])[-1][:150]
    return out, "ok"


def generate(g, out):
    _mark(g["id"])
    p, why = build(g, out, max(60, TIMEOUT - 60))
    if not p:
        print("sixinput: NOGEN", g.get("id"), why, file=sys.stderr)
        return False
    txt = open(p).read()
    if len(txt.encode()) > MAXB:
        print("sixinput: oversize", g.get("id"), len(txt.encode()), file=sys.stderr)
        os.remove(p)
        return False
    try:
        selfcheck(g, txt)
    except AssertionError as e:
        print("sixinput: selfcheck failed", g.get("id"), e, file=sys.stderr)
        os.remove(p)
        return False
    return out


if __name__ == "__main__":
    import time, collections
    gj = json.load(open(sys.argv[1]))
    lim = int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 9
    od = sys.argv[3] if len(sys.argv) > 3 else "/tmp/sixinput_out"
    os.makedirs(od, exist_ok=True)
    stats = collections.Counter()
    for g in gj["gaps"]:
        if table(g) is None:
            continue
        if lim <= 0:
            break
        lim -= 1
        t0 = time.time()
        p = os.path.join(od, g["id"].replace("-", "_") + ".lean")
        q, why = build(g, p)
        if q:
            txt = open(q).read()
            selfcheck(g, txt)
            why = "ok" if len(txt.encode()) <= MAXB else "oversize"
        stats[why.split(":")[0][:40]] += 1
        print(g["id"], why, f"{time.time() - t0:.1f}s", flush=True)
    print(dict(stats))
