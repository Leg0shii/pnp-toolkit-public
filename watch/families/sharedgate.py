"""sharedgate: two or more outputs sharing inputs (sums of products), exact gate counts with fan-in two
(seat meta "shared-gate", first posted as L-meta-15074 .. 15076):

  lower  ¬ ∃ (C : Circuit) (o : Fin K → ℕ), FanInTwo C ∧ C.size ≤ S ∧ ∀ x : Fin N → Bool,
           (C.wires (List.ofFn x)).getD (o 0) false = (F0 x) ∧ ... ∧ (...).getD (o (K-1)) false = (F(K-1) x)
  upper  the same without ¬ (a witness circuit, emitted only when its size is at most S; 15076 'at most 5' is FALSE)
Each F_j is an OR of AND terms of inputs (x a && x b || x c && x d ...).

Generator: w9's team/c15/gen2.py (degree count of the accepted L_meta_11868 for lower rows, explicit circuit + simp
for upper rows; falls back to Research's gen_restrict.py + restrict_core.lean, the general restriction bound
K(2t-1) for K outputs of t shared-factor terms, when the degree count is too weak: 3- and 4-output lowers),
vendored in _sharedgate/; SHAREDGATE_GEN overrides the path. gen2 exit 2 (NONE) = no file: the
round loop / AI workers keep the step. Fast (seconds), so it runs inline (fast lane)."""
import os, re, subprocess, sys, tempfile

NAME = "sharedgate"
TRUSTED = True        # acceptance (PIPELINE.md s2): 3 cloud-checked samples, see the commit message
DESC = ("Shared-gate row: lower bound by the input-degree count of the accepted L-meta-11868 (k-sandhu, Apache-2.0), "
        "or an explicit witness circuit checked by decide (credited in the file).")
HERE = os.path.dirname(os.path.abspath(__file__))
GEN = os.environ.get("SHAREDGATE_GEN", os.path.join(HERE, "_sharedgate", "gen2.py"))
MAXB = 524288
_P = "PEqualNP."
R_HEAD = re.compile(r"^(¬ )?∃ \(C : PEqualNP\.CircuitLowerBounds\.Circuit\) \(o : Fin (\d+) → ℕ\), "
                    r"PEqualNP\.MetaComplexity\.FanInTwo C ∧ C\.size ≤ (\d+) ∧ ∀ x : Fin (\d+) → Bool, (.*)$", re.S)
R_OUT = re.compile(r"^\(C\.wires \(List\.ofFn x\)\)\.getD \(o (\d+)\) false = \(([^()]*)\)$")
R_TERM = re.compile(r"^x \d+( && x \d+)*$")


def parse(g):
    """{'lower', 'K', 'N', 'S', 'outs': [[term, ...] per output, each term a tuple of input indices]} or None."""
    st = " ".join((g.get("statement") or "").split())
    m = R_HEAD.match(st)
    if not m:
        return None
    lower, K, S, N = bool(m.group(1)), int(m.group(2)), int(m.group(3)), int(m.group(4))
    parts = m.group(5).split(" ∧ ")
    if len(parts) != K or not (1 <= K <= 8 and 1 <= N <= 16 and S <= 64):
        return None
    outs = []
    for j, p in enumerate(parts):
        mo = R_OUT.match(p)
        if not mo or int(mo.group(1)) != j:
            return None
        terms = []
        for t in mo.group(2).split(" || "):
            if not R_TERM.match(t):
                return None
            v = tuple(int(x) for x in re.findall(r"\d+", t))
            if any(i >= N for i in v):
                return None
            terms.append(v)
        outs.append(terms)
    return {"lower": lower, "K": K, "N": N, "S": S, "outs": outs}


def canon(p):
    o = " ∧ ".join(f"(C.wires (List.ofFn x)).getD (o {j}) false = ({' || '.join(' && '.join(f'x {i}' for i in t) for t in ts)})"
                   for j, ts in enumerate(p["outs"]))
    s = (f"∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : Fin {p['K']} → ℕ), PEqualNP.MetaComplexity.FanInTwo C ∧ "
         f"C.size ≤ {p['S']} ∧ ∀ x : Fin {p['N']} → Bool, {o}")
    return ("¬ " + s) if p["lower"] else s


def naive_size(p):
    """Gates of the obvious circuit (one AND chain per term, one OR chain per output): an upper witness exists at S >= this."""
    return sum(sum(len(t) - 1 for t in ts) + len(ts) - 1 for ts in p["outs"])


def match(g):
    p = parse(g)
    if p is None or canon(p) != " ".join(g["statement"].split()):
        return False
    if not p["lower"] and naive_size(p) > p["S"]:
        return False          # the generator's witness would not fit: leave it (it may be false, like 15076)
    return os.path.exists(GEN)


def fast(g):
    return True


def generate(g, out):
    d = tempfile.mkdtemp(prefix="sg_")
    try:
        sp = os.path.join(d, "st.txt")
        with open(sp, "w") as f:
            f.write(g["statement"])
        r = subprocess.run([sys.executable, GEN, sp, g["id"], out], capture_output=True, text=True, timeout=120)
        print("sharedgate:", g["id"], r.returncode, (r.stdout.strip().splitlines() or [""])[-1][:120], file=sys.stderr)
        if r.returncode or not os.path.exists(out):
            return False
        txt = open(out).read()
        # upper rows: gen2's `decide +kernel` over all 2^N inputs needs > 13 GB at N = 12 (cloud, killed); a symbolic
        # simp over the wire list checks every size seen (6..16 inputs, 2-3 outputs) in about 3 s and 2.8 GB
        a = ":= by\n  decide +kernel\n\nend "
        if not parse(g)["lower"] and txt.count(a) == 1:
            txt = txt.replace(a, ":= by\n  intro x\n  simp [circ, outs, Circuit.wires, GateOp.eval, List.ofFn_succ, Bool.or_assoc]\n\nend ")
            with open(out, "w") as f:
                f.write(txt)
        if len(txt.encode()) > MAXB:
            return False
        return out
    except subprocess.TimeoutExpired:
        return False
    finally:
        import shutil
        shutil.rmtree(d, ignore_errors=True)
