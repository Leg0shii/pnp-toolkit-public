#!/usr/bin/env python3
"""find9not.py: exact SAT synthesis for the 'tie6-find' steps (Lead delta 27, 2026-11-25):
  "Six-input monotone f, table A*2^32+B: a fan-in-two circuit of at most S gates with a one-input NOT gate computes f."
Finds S gates (AND/OR reading two wires, NOT reading one wire, at least one NOT), 64 rows, output = last gate,
then writes the Lean file (gate kinds, gate count, decide +kernel over the 64 inputs).
Run: find9not.py L-meta-N A B [S=9] [OUTDIR]    env TIMEOUT (s, default 3000), SOLVER (cadical153)
Prints 'OK path' / 'UNSAT' / 'TIMEOUT'."""
import os, sys, time, threading
from pysat.solvers import Solver

NIN = 6


def synth(T, S, timeout):
    nv = [0]
    def new():
        nv[0] += 1; return nv[0]
    W = NIN + S
    # x[w][r]: wire value; inputs are constants (True/False), gates are variables
    x = [[bool((r >> w) & 1) for r in range(64)] for w in range(NIN)] + [[new() for r in range(64)] for j in range(S)]
    cls = []
    def lit(v, pos):     # literal for "wire value == pos"; constants returned as True/False
        if isinstance(v, bool): return v == pos
        return v if pos else -v
    def add(c):
        out = []
        for l in c:
            if l is True: return
            if l is False: continue
            out.append(l)
        cls.append(out)
    sel = []; notsel = []
    for j in range(S):
        w = NIN + j; ch = []
        for a in range(w):
            for b in range(a + 1, w):
                for t in ("and", "or"):
                    s = new(); ch.append((s, t, a, b))
                    for r in range(64):
                        xa, xb, xj = x[a][r], x[b][r], x[w][r]
                        if t == "and":
                            add([-s, lit(xj, False), lit(xa, True)]); add([-s, lit(xj, False), lit(xb, True)])
                            add([-s, lit(xj, True), lit(xa, False), lit(xb, False)])
                        else:
                            add([-s, lit(xj, True), lit(xa, False)]); add([-s, lit(xj, True), lit(xb, False)])
                            add([-s, lit(xj, False), lit(xa, True), lit(xb, True)])
            s = new(); ch.append((s, "not", a, None)); notsel.append(s)
            for r in range(64):
                xa, xj = x[a][r], x[w][r]
                add([-s, lit(xj, True), lit(xa, True)]); add([-s, lit(xj, False), lit(xa, False)])
        cls.append([c[0] for c in ch]); sel.append(ch)
    # output = last gate
    for r in range(64):
        cls.append([x[W - 1][r] if (T >> r) & 1 else -x[W - 1][r]])
    cls.append(notsel)
    # no dead gates: gate j < S-1 is read by a later gate
    for j in range(S - 1):
        w = NIN + j
        cls.append([c[0] for k in range(j + 1, S) for c in sel[k] if c[2] == w or c[3] == w])
    if os.environ.get("SB") == "1":   # symmetry breaking: if gate j+1 does not read gate j, its choice index is not below gate j's
        order = {}
        for j in range(S):
            for i, c in enumerate(sel[j]): order[c[0]] = (c[2], c[3] if c[3] is not None else -1, c[1])
        for j in range(S - 1):
            w = NIN + j
            for c in sel[j]:
                for d in sel[j + 1]:
                    if d[2] != w and d[3] != w and order[d[0]] < order[c[0]]:
                        cls.append([-c[0], -d[0]])
    with Solver(name=os.environ.get("SOLVER", "cadical153"), bootstrap_with=cls) as so:
        tm = threading.Timer(timeout, lambda: so.interrupt())
        tm.start()
        try:
            res = so.solve_limited(expect_interrupt=True)
        finally:
            tm.cancel()
        if res is None: return "TIMEOUT"
        if not res: return "UNSAT"
        m = set(l for l in so.get_model() if l > 0)
    gates = []
    for j in range(S):
        on = [c for c in sel[j] if c[0] in m]
        on.sort(key=lambda c: c[1] != "not")
        _, t, a, b = on[0]
        gates.append((t, [a] if t == "not" else [a, b]))
    return gates


def check(gates, T):
    for r in range(64):
        w = [bool((r >> i) & 1) for i in range(NIN)]
        for t, ins in gates:
            v = [w[i] for i in ins]
            w.append(all(v) if t == "and" else any(v) if t == "or" else not v[0])
        if w[-1] != bool((T >> r) & 1): return False
    return any(t == "not" for t, _ in gates)


def lean(step, A, B, S, gates):
    N = step.split("-")[-1]; ns = f"PEqualNP.Outside.L_meta_{N}"
    tab = f"{A} * 2 ^ 32 + {B}"
    circ = ", ".join(f"⟨.{t}, [{', '.join(map(str, ins))}]⟩" for t, ins in gates)
    out = NIN + len(gates) - 1
    k = next(j for j, (t, _) in enumerate(gates) if t == "not")
    nota = gates[k][1][0]
    stmt = (f"∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ (∃ g ∈ C.gates, "
            f"g.op = PEqualNP.CircuitLowerBounds.GateOp.not ∧ g.inputs.length = 1) ∧ C.size ≤ {S} ∧ ∀ x : Fin 6 → Bool, "
            f"C.eval (List.ofFn x) = Nat.testBit ({tab}) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)")
    rc = " | ".join(["rfl"] * len(gates))
    return f"""import PEqualNP.Defs

namespace {ns}

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- The circuit is new, found by our own exact SAT search (AND/OR gates reading two wires, NOT gates reading one).
-- The check follows the pattern of Helpers.ExactMaj3 in this repository: gate kinds, gate count, decide on all inputs.

def idx6 (x : Fin 6 → Bool) : ℕ :=
  (if x 0 then 2 ^ 0 else 0) + (if x 1 then 2 ^ 1 else 0) + (if x 2 then 2 ^ 2 else 0) +
    (if x 3 then 2 ^ 3 else 0) + (if x 4 then 2 ^ 4 else 0) + (if x 5 then 2 ^ 5 else 0)

theorem sum_eq (x : Fin 6 → Bool) : (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) = idx6 x := by
  rw [Fin.sum_univ_six]; rfl

def target (x : Fin 6 → Bool) : Bool := Nat.testBit ({tab}) (idx6 x)

def witness : Circuit := ⟨[{circ}], {out}⟩

theorem witnessFanIn : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with {rc} <;> simp

theorem witnessNot : ∃ g ∈ witness.gates, g.op = GateOp.not ∧ g.inputs.length = 1 :=
  ⟨⟨.not, [{nota}]⟩, by simp [witness], rfl, rfl⟩

set_option maxRecDepth 100000 in
theorem witnessCorrect : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by
  decide +kernel

end {ns}

open {ns} PEqualNP.MetaComplexity in
theorem {ns} : {stmt} := by
  refine ⟨witness, witnessFanIn, witnessNot, by decide, fun x => ?_⟩
  rw [witnessCorrect x, sum_eq]; rfl
"""


def main():
    step, A, B = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    S = int(sys.argv[4]) if len(sys.argv) > 4 else 9
    od = sys.argv[5] if len(sys.argv) > 5 else "."
    T = A * 2 ** 32 + B
    t0 = time.time()
    g = synth(T, S, float(os.environ.get("TIMEOUT", "3000")))
    if isinstance(g, str):
        print(step, g, int(time.time() - t0), flush=True); return
    assert check(g, T), "model check failed"
    p = os.path.join(od, f"L_meta_{step.split('-')[-1]}.lean")
    open(p, "w").write(lean(step, A, B, S, g))
    print(step, "OK", p, int(time.time() - t0), g, flush=True)


if __name__ == "__main__":
    main()
