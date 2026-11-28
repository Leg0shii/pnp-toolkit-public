"""vcirc.py T KMAX GID out_dir: value step `HasCircuitSize 4 (table T) K ∧ ∀ t, ... → K ≤ t` (AND/OR/NOT, fan-in
two, every gate counted). Upper half: an exact-size circuit from circsat2 (smallest K <= KMAX). Lower half:
LinkN.enc2 4 (K-1) (rowFun 4 fn) [0..15] refuted by CaDiCaL (pysat DRUP -> RUP hints, packed for checkW), then
LinkN.size_of_unsat2. K = 1 uses the decide argument of the accepted V_meta_9565__k1. File shape of the accepted
V_meta_9514__k5 (same repository, Apache-2.0). Prints `K module path bytes` or `NONE reason`."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
from pysat.solvers import Solver
import circsat2, vgen

ROWS16 = list(range(16))
G = "PEqualNP.CircuitLowerBounds"


def fexp(T):
    return f"(fun x : Fin 4 → Bool => ({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))"


def upper(T, kmax):
    rows = [(tuple(bool((r >> i) & 1) for i in range(4)), bool((T >> r) & 1)) for r in ROWS16]
    for k in range(1, kmax + 1):
        g = circsat2.find(4, rows, k, allow_not=True)
        if isinstance(g, list):
            return k, g
    return None, None


def replay(T, gates):
    for r in ROWS16:
        w = [bool((r >> i) & 1) for i in range(4)]
        for op, ins in gates:
            v = [w[i] for i in ins]
            w.append(all(v) if op == "and" else any(v) if op == "or" else not v[0])
        if w[-1] != bool((T >> r) & 1):
            return False
    return True


def circ(gates):
    return ", ".join(f"⟨{G}.GateOp.{o}, [{', '.join(map(str, ins))}]⟩" for o, ins in gates)


def pack_cert(steps, m, clauses):
    """vgen.emit's packing (trim to the empty clause, RUP hints with units, keys, W-bit words)."""
    def lit(x): return 2 * x if x > 0 else 2 * (-x) + 1
    adds = {s[0]: s for s in steps}
    need = {steps[-1][0]}; stack = [steps[-1][0]]
    while stack:
        for h in adds[stack.pop()][2]:
            if h > m and h not in need: need.add(h); stack.append(h)
    steps = [s for s in steps if s[0] in need]
    cl = {i: [lit(x) for x in c] for i, c in clauses.items()}
    new = []
    for i, lits, hints in steps:
        Fs = set(lit(x) for x in lits); hout = []; ok = False
        for h in hints:
            U = set(cl[h]) - Fs
            if not U:
                hout.append(h); ok = True; break
            assert len(U) == 1, (i, h, U)
            u = next(iter(U)); hout += [h, u]; Fs.add(u ^ 1)
        assert ok
        new.append((i, [lit(x) for x in lits], hout))
    steps = new
    uses = Counter(h for _, _, hs in steps for h in hs[0::2])
    key = {}
    for h in sorted(h for h in uses if h <= m): key[h] = len(key)
    for i, _, _ in steps: key[i] = len(key)
    fk = [key[i + 1] + 1 if i + 1 in key else 0 for i in range(m)]
    toks = [t for (i, lits, hs) in steps for t in ([key[i]] + lits + [0] + [key[x] if j % 2 == 0 else x for j, x in enumerate(hs)])]
    W = max(max(toks), max(fk)).bit_length()
    Kp = 1024 // W
    def pack(ts):
        ws = []
        for k in range(0, len(ts), Kp):
            w = 1
            for t in reversed(ts[k:k + Kp]): w = (w << W) | t
            ws.append(w)
        return ws
    hexl = lambda ws: '[\n' + ',\n'.join(hex(w) for w in ws) + ']'
    return W, hexl(pack(fk)), hexl(pack(toks)), len(steps)


def final(mod, T, K):
    ns = f"PEqualNP.Outside.{mod}"
    f = fexp(T)
    return (f"theorem {ns} : PEqualNP.MetaComplexity.HasCircuitSize 4 {f} {K} ∧\n"
            f"  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 {f} t → {K} ≤ t :=\n"
            f"  ⟨{ns}.upper, {ns}.lower⟩\n")


def upper_block(T, K, gates):
    alts = " | ".join(["rfl"] * K)
    return f"""def w : {G}.Circuit := ⟨[{circ(gates)}], {4 + K - 1}⟩

theorem fint : PEqualNP.MetaComplexity.FanInTwo w := by
  intro g hg
  simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with {alts}
  all_goals simp

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 4 {fexp(T)} {K} :=
  ⟨w, fint, by decide, by decide +kernel⟩
"""


def emit_k1(mod, T, gates):
    ns = f"PEqualNP.Outside.{mod}"
    return f"""import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

-- Shape of the accepted V_meta_9565__k1 (same repository, Apache-2.0).
namespace {ns}
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

{upper_block(T, 1, gates)}
theorem lower (t : ℕ) (h : PEqualNP.MetaComplexity.HasCircuitSize 4 {fexp(T)} t) : 1 ≤ t := by
  by_contra hlt
  obtain ⟨D, hD, hs, hr⟩ := h
  obtain ⟨gs, o⟩ := D
  have hg : gs = [] := List.length_eq_zero_iff.mp (by simpa [{G}.Circuit.size] using (by omega : {G}.Circuit.size ⟨gs, o⟩ = 0))
  subst hg
  by_cases ho : o < 4
  · revert hr; clear hs hD; revert ho; revert o; decide +kernel
  · have hz : ∀ x : Fin 4 → Bool, ({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) = false := fun x => by
      refine Eq.trans (Eq.symm (hr x)) ?_
      simp only [{G}.Circuit.eval, {G}.Circuit.wires, List.foldl_nil]
      exact List.getD_eq_default _ _ (by simp; omega)
    revert hz; decide +kernel

end {ns}

{final(mod, T, 1)}"""


def emit(mod, T, K, gates, solver="cd"):
    S = K - 1
    F = vgen.cnf(T, S, n=4, rows=ROWS16)
    s = Solver(name=solver, bootstrap_with=F, with_proof=True)
    if s.solve():
        return None, "lower-SAT"
    steps, m, clauses = vgen.drup_to_steps(F, s.get_proof())
    if not steps or steps[-1][1]:
        return None, "no-empty"
    W, kw, pw, n = pack_cert(steps, m, clauses)
    ns = f"PEqualNP.Outside.{mod}"
    return f"""import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

-- Shape of the accepted V_meta_9514__k5 (same repository, Apache-2.0). The certificate is a CaDiCaL proof with
-- RUP hints for LinkN.enc2 4 {S} on the 16 rows, checked by checkW; LinkN.size_of_unsat2 gives the bound.
namespace {ns}
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def fn (x : Fin 4 → Bool) : Bool := ({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rows : List ℕ := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

def F : List (List ℕ) := enc2 4 {S} (rowFun 4 fn) rows

def kw : List Nat := {kw}

noncomputable def kk : List Nat := unpack {W} kw

def pw : List Nat := {pw}

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat : ¬ FormulaSat F :=
  checkW_sound F kk {W} pw (by decide +kernel)

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 {fexp(T)} t →
    {K} ≤ t :=
  size_of_unsat2 4 {S} fn rows (by decide) unsat

{upper_block(T, K, gates)}
end {ns}

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
{final(mod, T, K)}""", n


def generate(T, kmax, gid, out_dir, solvers=("cd", "cd19", "g4", "lgl")):
    K, gates = upper(T, kmax)
    if K is None:
        return None, "no circuit <= %d" % kmax
    if not replay(T, gates):
        return None, "replay failed"
    mod = f"V_{gid.replace('L-', '').replace('-', '_')}__k{K}"
    path = os.path.join(out_dir, mod + ".lean")
    if K == 1:
        txt = emit_k1(mod, T, gates)
    else:
        txt = None
        for sv in solvers:      # several solvers: keep the smallest file (CI limit 524288 bytes)
            try:
                t, why = emit(mod, T, K, gates, sv)
            except Exception as e:
                continue
            if t and (txt is None or len(t.encode()) < len(txt.encode())):
                txt = t
            if txt and len(txt.encode()) < 400000:
                break
        if txt is None:
            return None, "no refutation"
    if len(txt.encode()) > 524288:
        return None, "oversize %d" % len(txt.encode())
    open(path, "w").write(txt)
    return path, (K, mod, len(txt.encode()))


if __name__ == "__main__":
    T, kmax, gid, od = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
    p, info = generate(T, kmax, gid, od)
    print(*(info if p else ("NONE", info)), p or "")
