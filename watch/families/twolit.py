"""twolit (Lead 15:46 UTC 26 Nov, makers' templates tl5-*/tl6-*): ceilings on N SHARED wires, input = points i and j lit
  ∃ C : Circuit, FanInTwo C (or Monotone2 C) ∧ C.size ≤ K ∧
    ∀ i j : Fin N, C.eval (List.ofFn fun k : Fin N => decide (k = i ∨ k = j)) = (M : ℕ).testBit (N * min i.val j.val + max i.val j.val)
Circuit sources, smallest first: the gate list in the desk sketch (held units, "AND(a,b), OR(a,b), NOT(a)", gate k is
wire N + k), the witness tables table/twolit/*.json (keys "N:M:not" / "N:M:ao" or a step id; value {gates, out}),
the watcher's learned twolit_lib.json, and (optional, env TWOLIT_CGP2 = path of a cgp2 binary) a short cgp2 search.
Every circuit is checked in Python on all N(N+1)/2 inputs (missing wire reads false, like Circuit.wires/getD); the
Monotone2 form needs AND/OR only. Proof: witness, gate check by decide +kernel, size by decide, the ∀ i j by decide +kernel
(compiles in 3-5 s at N = 5 and 6, both forms, w12 15:40)."""
import glob, json, os, re, subprocess, sys, tempfile

NAME = "twolit"
TRUSTED = True
# asknext pre-armed probes: a YES on a list whose name matches this is solvable here (held lists carry
# the circuit in the sketch); search lists are not
PREARM = r"^tl\d+b?-(ao|not)-held"
DESC = ("Two-lit-points circuit on N shared wires: an explicit fan-in-two circuit (AND/OR or AND/OR/NOT) from the desk "
        "sketch or the witness table, checked on every input with one or two points lit by decide in the file.")
TK = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
TAB = os.path.join(TK, "table", "twolit")
HOME = os.environ.get("WATCH_HOME", os.path.expanduser("~/pnp-desk/watch"))
LEARN = os.path.join(HOME, "twolit_lib.json")
MAXB = 524288
OPS = {"and": 0, "or": 1, "not": 2}
R = re.compile(r"^∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.(FanInTwo|Monotone2) C ∧ "
               r"C\.size ≤ (\d+) ∧ ∀ i j : Fin (\d+), C\.eval \(List\.ofFn fun k : Fin \3 => decide \(k = i ∨ k = j\)\) = "
               r"\((0x[0-9a-fA-F]+|\d+) : ℕ\)\.testBit \(\3 \* min i\.val j\.val \+ max i\.val j\.val\)$")
SKG = re.compile(r"\b(AND|OR|NOT)\s*\(\s*(\d+)\s*(?:,\s*(\d+)\s*)?\)")
SKO = re.compile(r"output (?:is )?(?:wire )?(\d+)", re.I)
_Q = {}


def parse(st):
    m = R.match(" ".join((st or "").split()))
    if not m:
        return None
    form, k, n, M = m.group(1), int(m.group(2)), int(m.group(3)), int(m.group(4), 0)
    if not 2 <= n <= 8:
        return None
    return {"n": n, "M": M, "k": k, "mono": form == "Monotone2"}


def rows(n):
    return [(i, j) for i in range(n) for j in range(i, n)]


def check(p, gates, out):
    """gates [[op, [ins]]...]; True iff the circuit is legal for the form and right on every two-lit input"""
    n, M = p["n"], p["M"]
    for op, ins in gates:
        if op not in OPS or not 1 <= len(ins) <= 2 or (p["mono"] and op == "not"):
            return False
    for i, j in rows(n):
        w = [int(x == i or x == j) for x in range(n)]
        for op, ins in gates:
            v = [w[a] if a < len(w) else 0 for a in ins]
            w.append(v[0] & v[-1] if op == "and" else v[0] | v[-1] if op == "or" else 1 - v[0])
        if (w[out] if out < len(w) else 0) != (M >> (n * i + j)) & 1:
            return False
    return True


def _norm(e):
    g = []
    for x in e.get("gates") or []:
        if isinstance(x, (list, tuple)) and len(x) == 3 and isinstance(x[0], int):   # cgp2 [op, a, b]
            op = ("and", "or", "not")[x[0]]
            g.append([op, [x[1]] if op == "not" else [x[1], x[2]]])
        else:
            g.append([str(x[0]).lower(), list(x[1])])
    return g, int(e.get("out", -1))


_TC = {}       # file -> (mtime, dict): lib5_all.json is 5 MB, read once per change, not once per unit


def _tables():
    D = {}
    for f in sorted(glob.glob(os.path.join(TAB, "*.json"))) + [LEARN]:
        try:
            mt = os.path.getmtime(f)
            if f not in _TC or _TC[f][0] != mt:
                _TC[f] = (mt, json.load(open(f)))
            D.update(_TC[f][1])
        except Exception:
            pass
    return D


def _sketch(p, sk):
    g = [[op.lower(), [int(a)] if op == "NOT" else [int(a), int(b or a)]] for op, a, b in SKG.findall(sk or "")]
    if not g:
        return None
    o = [int(x) for x in SKO.findall(sk or "")][-1:] + [p["n"] + len(g) - 1]
    for out in o:
        if check(p, g, out):
            return g, out
    return None


def _cgp2(p, secs=4):
    exe = os.environ.get("TWOLIT_CGP2")
    if not exe or not os.path.exists(exe):
        return None
    n, R_ = p["n"], rows(p["n"])
    fd, pf = tempfile.mkstemp(suffix=".txt")
    try:
        with os.fdopen(fd, "w") as f:
            f.write("%d %d\n" % (n, len(R_)))
            for x in range(n):
                f.write("".join(str(int(x == i or x == j)) for i, j in R_) + "\n")
            f.write("".join(str((p["M"] >> (n * i + j)) & 1) for i, j in R_) + "\n")
        r = subprocess.run([exe, pf, str(p["k"]), str(secs), "1", "1" if p["mono"] else "0"],
                           capture_output=True, text=True, timeout=secs + 10)
        d = json.loads(r.stdout.strip().splitlines()[-1])
        if d.get("gates"):
            g, o = _norm(d)
            if check(p, g, o):
                try:
                    L = json.load(open(LEARN)) if os.path.exists(LEARN) else {}
                    L[_key(p)] = {"gates": g, "out": o}
                    json.dump(L, open(LEARN, "w"))
                except Exception:
                    pass
                return g, o
    except Exception:
        return None
    finally:
        try:
            os.remove(pf)
        except OSError:
            pass
    return None


def _key(p):
    return "%d:%d:%s" % (p["n"], p["M"], "ao" if p["mono"] else "not")


def _quick(g):
    k = (g.get("id"), g.get("statement"))
    if k not in _Q:
        p = parse(g.get("statement"))
        best = None
        if p:
            cands = [_sketch(p, g.get("sketch"))]
            D = _tables()
            for key in (g.get("id"), _key(p)):
                if key in D:
                    try:
                        gg, o = _norm(D[key])
                        if check(p, gg, o):
                            cands.append((gg, o))
                    except Exception:
                        pass
            if p["mono"] is False:   # an AND/OR circuit also proves the FanInTwo form
                e = D.get("%d:%d:ao" % (p["n"], p["M"]))
                if e:
                    try:
                        gg, o = _norm(e)
                        if check(p, gg, o):
                            cands.append((gg, o))
                    except Exception:
                        pass
            cands = [c for c in cands if c and len(c[0]) <= p["k"]]
            best = min(cands, key=lambda c: len(c[0])) if cands else None
        _Q[k] = (p, best) if best else None
    return _Q[k]


def match(g):
    return fast(g)


def fast(g):
    try:
        return _quick(g) is not None
    except Exception:
        return False


def emit(gid, st, gates, out):
    mod = gid.replace("-", "_")
    gs = ", ".join("⟨.%s, [%s]⟩" % (op, ", ".join(map(str, ins))) for op, ins in gates)
    return f"""import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.{mod}_aux

def witness : Circuit :=
  ⟨[{gs}], {out}⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1,
    passed.2⟩

def monoTwoB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem monoTwoB_sound (C : Circuit) (h : monoTwoB C = true) : Monotone2 C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

end PEqualNP.Outside.{mod}_aux

open PEqualNP.Outside.{mod}_aux in
theorem PEqualNP.Outside.{mod} : {st} := by
  first
  | exact ⟨witness, witnessFit, by decide, by decide +kernel⟩
  | exact ⟨witness, monoTwoB_sound witness (by decide +kernel), by decide, by decide +kernel⟩
"""


def generate(g, out):
    q = _quick(g)
    if q is None:
        p = parse(g.get("statement"))
        r = _cgp2(p) if p else None
        if not r or len(r[0]) > p["k"]:
            return False
        q = _Q[(g.get("id"), g.get("statement"))] = (p, r)
    p, (gates, o) = q
    txt = emit(g["id"], " ".join(g["statement"].split()), gates, o)
    if len(txt.encode()) > MAXB or '"' in txt or "#" in txt:
        return False
    with open(out, "w") as f:
        f.write(txt)
    print("twolit:", g["id"], "bound", p["k"], "gates", len(gates), "mono" if p["mono"] else "not", file=sys.stderr)
    return out


if __name__ == "__main__":
    # self-test: w12's compiled samples (15:40 UTC), one per form at N = 5 and 6, gate lists as the sketch prints them
    os.environ.setdefault("WATCH_HOME", tempfile.mkdtemp())
    S = "∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.%s C ∧ C.size ≤ %d ∧ ∀ i j : Fin %d, C.eval (List.ofFn fun k : Fin %d => decide (k = i ∨ k = j)) = (%d : ℕ).testBit (%d * min i.val j.val + max i.val j.val)"
    T = [("Monotone2", 5, 8704, 3, "We hold a circuit of 3 gates (gate k is wire 5 + k): AND(3,2), AND(1,4), OR(5,6)."),
         ("FanInTwo", 5, 17314186, 11, "OR(1,0), OR(0,2), AND(1,6), AND(2,4), OR(3,7), OR(5,8), OR(4,1), NOT(10), OR(6,11), OR(12,9), AND(14,13)"),
         ("Monotone2", 6, 12583706, 8, "OR(1,4), AND(6,0), OR(0,5), AND(1,2), OR(3,7), OR(10,9), OR(8,6), AND(12,11)"),
         ("FanInTwo", 6, 12765221, 11, "OR(2,4), OR(3,1), OR(4,7), OR(2,8), AND(7,5), NOT(8), AND(3,6), OR(10,11), OR(0,9), OR(12,13), AND(15,14)")]
    ok = True
    for form, n, M, k, sk in T:
        g = {"id": "L-meta-T%d%s" % (n, form[0]), "statement": S % (form, k, n, n, M, n), "sketch": sk, "title": ""}
        bad = dict(g, statement=S % (form, k, n, n, M ^ 2, n))
        r = match(g) and not match(bad)
        d = tempfile.mkdtemp()
        r = r and bool(generate(g, os.path.join(d, "x.lean")))
        print(form, n, M, k, "OK" if r else "FAIL")
        ok = ok and r
    sys.exit(0 if ok else 1)
