"""notgate9: "Six-input monotone f, table A * 2^32 + B: a fan-in-two circuit of at most S gates with a one-input NOT
gate computes f" (Lead delta 27; first posted as L-meta-16084 .. 16093, S = 9). Positive rows only:
  ∃ C : Circuit, FanInTwo C ∧ (∃ g ∈ C.gates, g.op = GateOp.not ∧ g.inputs.length = 1) ∧ C.size ≤ S ∧
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (A * 2 ^ 32 + B) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
Generator: w7's exact SAT synthesis find9not.py (team/notgate/; AND/OR reading two wires, NOT reading one, at least
one NOT; proof = gate kinds + gate count + decide +kernel over the 64 inputs), vendored in _notgate9/;
NOTGATE9_GEN overrides the path, NOTGATE9_TIMEOUT (s, default 1500) bounds one search. No solver, UNSAT or TIMEOUT
= no file: the round loop / AI workers keep the step.
Self-test: python3 watch/families/notgate9.py gaps.json [--gen [N]]   (match + parse every row; --gen runs N searches)."""
import os, re, shutil, subprocess, sys, tempfile

NAME = "notgate9"
TRUSTED = True        # file = explicit circuit checked by decide in Lean; nothing is trusted outside the kernel
BACKGROUND = True     # SAT search, seconds to minutes: watch.py runs generate() in watch/bggen.py
DESC = ("One-NOT circuit row: an explicit fan-in-two circuit found by exact SAT synthesis, checked by decide on all 64 "
        "inputs (gate kinds and gate count by simp/decide).")
HERE = os.path.dirname(os.path.abspath(__file__))
GEN = os.environ.get("NOTGATE9_GEN", os.path.join(HERE, "_notgate9", "find9not.py"))
TIMEOUT = int(os.environ.get("NOTGATE9_TIMEOUT", "1500"))
MAXB = 524288

R_STMT = re.compile(
    r"^∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.FanInTwo C ∧ \(∃ g ∈ C\.gates, "
    r"g\.op = PEqualNP\.CircuitLowerBounds\.GateOp\.not ∧ g\.inputs\.length = 1\) ∧ C\.size ≤ (\d+) ∧ "
    r"∀ x : Fin 6 → Bool, C\.eval \(List\.ofFn x\) = Nat\.testBit \((\d+) \* 2 \^ 32 \+ (\d+)\) "
    r"\(∑ i : Fin 6, if x i then 2 \^ \(i : ℕ\) else 0\)$")


def parse(g):
    """{'S', 'A', 'B', 'T'} or None. Rows outside 0 <= B < 2^32, 0 <= A < 2^32 or S outside 1..40 are left alone."""
    m = R_STMT.match(" ".join((g.get("statement") or "").split()))
    if not m:
        return None
    S, A, B = int(m.group(1)), int(m.group(2)), int(m.group(3))
    if not (1 <= S <= 40 and A < 2 ** 32 and B < 2 ** 32):
        return None
    return {"S": S, "A": A, "B": B, "T": A * 2 ** 32 + B}


def monotone(T):
    return all(not ((T >> r) & 1) or ((T >> (r | (1 << i))) & 1) for r in range(64) for i in range(6))


def match(g):
    return parse(g) is not None and os.path.exists(GEN)


def generate(g, out):
    p = parse(g)
    if p is None:
        return False
    d = tempfile.mkdtemp(prefix="ng9_")
    try:
        env = dict(os.environ, TIMEOUT=str(TIMEOUT))
        r = subprocess.run([sys.executable, GEN, g["id"], str(p["A"]), str(p["B"]), str(p["S"]), d],
                           capture_output=True, text=True, timeout=TIMEOUT + 120, env=env)
        last = (r.stdout.strip().splitlines() or [""])[-1]
        print("notgate9:", g["id"], r.returncode, last[:160], file=sys.stderr)
        f = os.path.join(d, "L_meta_" + g["id"].split("-")[-1] + ".lean")
        if r.returncode or " OK " not in f" {last} " or not os.path.exists(f):
            return False
        if os.path.getsize(f) > MAXB:
            return False
        shutil.copyfile(f, out)
        return out
    except subprocess.TimeoutExpired:
        return False
    finally:
        shutil.rmtree(d, ignore_errors=True)


if __name__ == "__main__":
    import json
    d = json.load(open(sys.argv[1]))
    gs = d.get("gaps", d) if isinstance(d, dict) else d
    rows = [g for g in gs if "one-input NOT gate computes f" in (g.get("title") or "")]
    ok = [g for g in rows if parse(g)]
    print(f"{len(rows)} rows with the title, {len(ok)} parsed, solver {'present' if os.path.exists(GEN) else 'MISSING'} ({GEN})")
    for g in rows:
        p = parse(g)
        print(g["id"], "PARSE-FAIL" if not p else f"S={p['S']} A={p['A']} B={p['B']} monotone={monotone(p['T'])} match={match(g)}")
    if "--gen" in sys.argv:
        k = sys.argv.index("--gen"); n = int(sys.argv[k + 1]) if len(sys.argv) > k + 1 else 1
        od = tempfile.mkdtemp(prefix="ng9test_")
        for g in ok[:n]:
            o = os.path.join(od, "L_meta_" + g["id"].split("-")[-1] + ".lean")
            print(g["id"], "->", generate(g, o))
