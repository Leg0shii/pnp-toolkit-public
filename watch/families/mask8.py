"""mask8 (Lead 14:09 UTC 26 Nov, the 8x8 wave): monotone mask rows
  PEqualNP.Represents.RepSizeAtMost (fun u v : Fin N => (M : ℕ).testBit (c * u.val + v.val)) K
= some AND/OR circuit of fan-in two (Monotone2) with at most K gates represents the mask on the one-a-side promise.
Lookup only: table/mask/lib.json ("N:bits" row-major, w12's msync and masklib harvest), plus the watcher's learned
mask_lib.json; the identity labelling and the transpose are tried (no complement: a NOT is not monotone), the circuit
is checked in Python on all N*N promise inputs and must use AND/OR only. Proof layout: w12's write_mono
(team/w12/nocirc/sample_mask8.lean): monoTwoB checked by decide +kernel, size by decide, Represents by decide +kernel."""
import json, os, re, sys, time

NAME = "mask8"
TRUSTED = True
DESC = ("Monotone bipartite-mask circuit: an explicit AND/OR circuit of fan-in two from the mask library, checked on "
        "every one-a-side input by decide in the file.")
TK = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(TK, "table", "mask"))
import masklib as mk  # noqa: E402

HOME = os.environ.get("WATCH_HOME", os.path.expanduser("~/pnp-desk/watch"))
LEARN = os.path.join(HOME, "mask_lib.json")
MAXB = 524288
R = re.compile(r"^PEqualNP\.Represents\.RepSizeAtMost \(fun u v : Fin (\d+) => \((\d+) : ℕ\)\.testBit "
               r"\((\d+) \* u\.val \+ v\.val\)\) (\d+)$")
_Q = {}
# rect45b (Lead 15:41 C): RepSizeAtMost on an R by C mask (4 by 5). Witnesses: table/mask/rect45b.json (Lead's cgp
# search, team/lead/cgp/wit_rect45b.json, synced to the toolkit), $WATCH_HOME/rect_lib.json, or the circuit printed in
# the sketch; each is checked here on all R*C one-a-side inputs (left wires 0..R-1, right R..R+C-1, gate k = wire R+C+k).
RR = re.compile(r"^PEqualNP\.Represents\.RepSizeAtMost \(fun \(u : Fin (\d+)\) \(v : Fin (\d+)\) => \((\d+) : ℕ\)\.testBit "
                r"\((\d+) \* u\.val \+ v\.val\)\) (\d+)$")
RECT = [os.path.join(TK, "table", "mask", "rect45b*.json"), os.path.join(HOME, "rect_lib.json")]   # Lead 15:55: one file per box
_RL = {"t": 0, "lib": {}}


def _rect_lib():
    if time.time() - _RL["t"] > 60:
        lib = {}
        import glob
        for f in [x for pat in RECT for x in sorted(glob.glob(pat))]:
            try:
                for e in json.load(open(f)).values():
                    if isinstance(e, dict) and {"R", "C", "mask", "gates", "out"} <= set(e):
                        k = (e["R"], e["C"], e["mask"])
                        if k not in lib or len(e["gates"]) < len(lib[k]["gates"]):
                            lib[k] = e
            except (OSError, ValueError, AttributeError):
                pass
        _RL.update(t=time.time(), lib=lib)
    return _RL["lib"]


def _rect_check(R, C, M, gates, out):
    for u in range(R):
        for v in range(C):
            w = [int(i == u) for i in range(R)] + [int(j == v) for j in range(C)]
            for op, ins in gates:
                x = [w[i] if 0 <= i < len(w) else 0 for i in ins]
                w.append(int(all(x)) if op == "and" else int(any(x)))
            if (w[out] if 0 <= out < len(w) else 0) != (M >> (C * u + v)) & 1:
                return False
    return True


def _rect(p, sketch=None):
    R_, C_, M = p["R"], p["C"], p["M"]
    best = None
    e = _rect_lib().get((R_, C_, M))
    if e and not e.get("not"):
        g = [["and" if op == 0 else "or", [a, b]] for op, a, b in e["gates"]]
        if _mono(g) and _rect_check(R_, C_, M, g, e["out"]):
            best = (g, e["out"])
    m = SK.search(sketch or "")
    if m and tuple(map(int, m.groups()[:4])) == (R_ - 1, R_, R_ + C_ - 1, R_ + C_):
        g = [[op.lower(), [int(a), int(b)]] for op, a, b in re.findall(r"(AND|OR)\((\d+),\s*(\d+)\)", m.group(5))]
        out = R_ + C_ + len(g) - 1
        if g and _mono(g) and _rect_check(R_, C_, M, g, out) and (best is None or len(g) < len(best[0])):
            best = (g, out)
    return best


def parse(st):
    m = R.match(" ".join((st or "").split()))
    if not m:
        r = RR.match(" ".join((st or "").split()))
        if r:
            Rn, Cn, M, c, k = map(int, r.groups())
            if 2 <= Rn <= 8 and 2 <= Cn <= 8 and c == Cn:
                return {"rect": True, "R": Rn, "C": Cn, "M": M, "c": c, "k": k, "n": max(Rn, Cn)}
        return None
    n, M, c, k = map(int, m.groups())
    if not 2 <= n <= 8 or c < n:
        return None
    return {"n": n, "M": M, "c": c, "k": k, "table": mk.table(n, M, c)}


def _mono(gates):
    return all(op in ("and", "or") and 1 <= len(ins) <= 2 for op, ins in gates)


def _lookup(p):
    """smallest checked AND/OR circuit for the table (identity labelling or transpose), or None"""
    n, T = p["n"], p["table"]
    best = None
    for L in (mk.load(), mk.load(LEARN)):
        for tr in (False, True):
            B = T if not tr else tuple(T[b * n + a] for a in range(n) for b in range(n))
            e = L.get(mk.key(n, B))
            if not e or not _mono(e["gates"]) or (best and len(e["gates"]) >= len(best[0])):
                continue
            g, o = e["gates"], e["out"]
            if tr:          # stored circuit reads B(a, b) = T(b, a): swap the left and right input wires
                g, o = mk.relabel(n, g, o, [n + i for i in range(n)] + [j for j in range(n)])
            if _mono(g) and mk.check(n, T, g, o):
                best = (g, o)
    return best


SK = re.compile(r"\(inputs 0-(\d+) left, (\d+)-(\d+) right, gate k is wire (\d+) \+ k\):\s*((?:(?:AND|OR)\(\d+,\s*\d+\)[,.\s]*)+)")


def _sketch(p, sketch):
    """Lead 15:14: the circuit the desk prints in the sketch ("We hold a circuit of 4 gates (inputs 0-4 left, 5-9 right,
    gate k is wire 10 + k): AND(3,5), OR(5,6), ..."), when the wire numbering is ours; checked like a library entry"""
    m = SK.search(sketch or "")
    n = p["n"]
    if not m or tuple(map(int, m.groups()[:4])) != (n - 1, n, 2 * n - 1, 2 * n):
        return None
    gates = [[op.lower(), [int(a), int(b)]] for op, a, b in re.findall(r"(AND|OR)\((\d+),\s*(\d+)\)", m.group(5))]
    out = 2 * n + len(gates) - 1
    return (gates, out) if gates and _mono(gates) and mk.check(n, p["table"], gates, out) else None


def _quick(g):
    k = (g.get("id"), g.get("statement"))
    if k not in _Q:
        p = parse(g.get("statement"))
        b = None
        if p and p.get("rect") and not (g.get("title") or "").startswith(("False", "It is false")):
            b = _rect(p, g.get("sketch"))
        elif p and not (g.get("title") or "").startswith(("False", "It is false")):
            b = _lookup(p)
            sk = _sketch(p, g.get("sketch"))
            if sk and (b is None or len(sk[0]) < len(b[0])):
                b = sk
        _Q[k] = (p, b) if b and len(b[0]) <= p["k"] else None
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

namespace PEqualNP.Outside.{mod}_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[{gs}], {out}⟩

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

theorem main : {st} :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), by decide, by decide +kernel⟩

end PEqualNP.Outside.{mod}_aux

theorem PEqualNP.Outside.{mod} : {st} :=
  PEqualNP.Outside.{mod}_aux.main
"""


def generate(g, out):
    q = _quick(g)
    if q is None:
        return False
    p, (gates, o) = q
    txt = emit(g["id"], " ".join(g["statement"].split()), gates, o)
    if len(txt.encode()) > MAXB or '"' in txt or "#" in txt:
        return False
    with open(out, "w") as f:
        f.write(txt)
    print("mask8:", g["id"], "bound", p["k"], "gates", len(gates), file=sys.stderr)
    return out


if __name__ == "__main__":
    # self-test: the sample file's circuit (L-meta-19810, mask 10184235645427475370, 29 gates, bound 32)
    import json, tempfile
    os.environ.setdefault("WATCH_HOME", tempfile.mkdtemp())
    n, M = 8, 10184235645427475370
    T = mk.table(n, M, 8)
    L = mk.load()
    e = L.get(mk.key(n, T)) or L.get(mk.key(n, tuple(T[b * n + a] for a in range(n) for b in range(n))))
    st = "PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 8 => (%d : ℕ).testBit (8 * u.val + v.val)) 32" % M
    g = {"id": "L-meta-19810", "statement": st, "title": ""}
    print("in lib:", bool(e), "match:", match(g))
    if match(g):
        d = tempfile.mkdtemp(); print("generate:", generate(g, os.path.join(d, "x.lean")))
