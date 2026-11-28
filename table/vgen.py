"""Value steps `HasLitSize 4 (table T) K ∧ ∀ t, HasLitSize 4 (table T) t → K ≤ t` (file V_meta_<id>__k<K>.lean).
Upper half: an AND/OR circuit on x0..x3, ¬x0..¬x3 found by SAT. Lower half: no FanInTwo circuit with K-1 gates
on those 8 inputs computes T on the 16 rows: CNF = LinkN.enc2 8 (K-1) gg rows clause by clause (as in
notes/data/lrat-link/gennot.py), DRUP from CaDiCaL (pysat), turned into RUP hints here, packed for
PEqualNP.Library.LRAT.Checker.checkW as in notes/data/lrat-link/genrow.py. The file has the shape of the
accepted V_meta_9726__k5 (same repository, Apache-2.0).
Usage: vgen.py T KMAX MODULE_SUFFIX out.lean   (prints K or NONE)"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from collections import Counter
from pysat.solvers import Cadical153
import circsat2

def litrow(r): return r + 16 * (15 - r)
ROWS = [litrow(r) for r in range(16)]

def upper(T, kmax):
    rows = [(tuple(bool((lr >> i) & 1) for i in range(8)), bool((T >> (lr % 16)) & 1)) for lr in ROWS]
    for k in range(1, kmax + 1):
        g = circsat2.find(8, rows, k, allow_not=False)
        if isinstance(g, list):
            return k, g
    return None, None

def cnf(T, s, n=8, rows=None):
    """LinkN.enc2 n s g rows; default: the 16 literal rows of HasLitSize 4. rows given: g r = bit r of T."""
    R = 1 << n; A = R + n + s + 2
    g = (lambda r: bool((T >> (r % 16)) & 1)) if rows is None else (lambda r: bool((T >> r) & 1))
    ROWS = globals()['ROWS'] if rows is None else rows
    def ix(kd, j, a): return (kd * (s + 1) + j) * A + a
    P = lambda v: v + 1; Q = lambda v: -(v + 1)
    L = lambda v, b: P(v) if b else Q(v)
    bit = lambda r, k: (r >> k) & 1 == 1
    F = []
    for j in range(s): F.append([P(ix(0, j, 0)), P(ix(0, j, 1)), P(ix(0, j, 2)), P(ix(0, j, 3))])
    for sd in (1, 2):
        for j in range(s): F.append([P(ix(sd, j, k)) for k in range(n + j + 1)])
    for sd in (1, 2):
        for j in range(s):
            for r in ROWS:
                for k in range(n + j + 1):
                    if k < n: F.append([Q(ix(sd, j, k)), L(ix(sd + 3, j, r), bit(r, k))])
                    elif k < n + j:
                        F.append([Q(ix(sd, j, k)), Q(ix(sd + 3, j, r)), P(ix(3, k - n, r))])
                        F.append([Q(ix(sd, j, k)), P(ix(sd + 3, j, r)), Q(ix(3, k - n, r))])
                    else: F.append([Q(ix(sd, j, k)), Q(ix(sd + 3, j, r))])
    for j in range(s):
        for r in ROWS:
            o0, o1, o2 = ix(0, j, 0), ix(0, j, 1), ix(0, j, 2)
            w, u1, u2 = ix(3, j, r), ix(4, j, r), ix(5, j, r)
            F += [[Q(o0), Q(w), P(u1)], [Q(o0), Q(w), P(u2)], [Q(o0), P(w), Q(u1), Q(u2)],
                  [Q(o1), P(w), Q(u1)], [Q(o1), P(w), Q(u2)], [Q(o1), Q(w), P(u1), P(u2)],
                  [Q(o2), P(w)], [Q(ix(0, j, 3)), P(w), P(u1)], [Q(ix(0, j, 3)), Q(w), Q(u1)]]
    F.append([P(ix(6, 0, k)) for k in range(n + s + 1)])
    for r in ROWS:
        for k in range(n + s + 1):
            if k < n:
                if bit(r, k) != g(r): F.append([Q(ix(6, 0, k))])
            elif k < n + s: F.append([Q(ix(6, 0, k)), L(ix(3, k - n, r), g(r))])
            elif g(r): F.append([Q(ix(6, 0, k))])
    pad = lambda j: ix(7, j, 0)
    F.append([P(ix(6, 0, n + s - 1)), P(pad(s - 1))])
    for j in range(s):
        F += [[Q(pad(j)), P(ix(0, j, 2))], [Q(pad(j)), P(ix(1, j, n + j))], [Q(pad(j)), P(ix(2, j, n + j))],
              [P(pad(j)), Q(ix(0, j, 2))], [P(pad(j)), Q(ix(1, j, n + j))], [P(pad(j)), Q(ix(2, j, n + j))]]
    for j in range(s - 1): F.append([Q(pad(j + 1)), P(pad(j))])
    for j in range(s):
        for i in range(j):
            F += [[Q(pad(i)), Q(ix(1, j, n + i))], [Q(pad(i)), Q(ix(2, j, n + i))]]
    for j in range(s):
        for k in range(n + j + 1):
            for l in range(k + 1):
                F.append([Q(ix(1, j, k)), Q(ix(2, j, l)), P(pad(j))] + ([P(ix(0, j, 3))] if l == k else []))
    for j in range(s - 1):
        F.append([P(ix(1, i, n + j)) for i in range(j + 1, s)] + [P(ix(2, i, n + j)) for i in range(j + 1, s)] + [P(pad(j))])
    for j in range(s):
        for k in range(n + j + 1): F.append([Q(ix(0, j, 3)), Q(ix(1, j, k)), P(ix(2, j, k))])
    for j in range(s):
        for i in range(j): F.append([Q(ix(0, j, 3)), Q(ix(0, i, 3)), Q(ix(1, j, n + i))])
    # lex (gennot.py always adds it)
    for j in range(s - 1):
        base = [P(pad(j)), P(ix(1, j + 1, n + j)), P(ix(2, j + 1, n + j))]
        for a in range(n + j + 1):
            for b in range(a):
                F.append([Q(ix(1, j, a)), Q(ix(1, j + 1, b))] + base)
            for c in range(n + j + 1):
                for d in range(c):
                    F.append([Q(ix(1, j, a)), Q(ix(1, j + 1, a)), Q(ix(2, j, c)), Q(ix(2, j + 1, d))] + base)
                F.append([Q(ix(1, j, a)), Q(ix(1, j + 1, a)), Q(ix(2, j, c)), Q(ix(2, j + 1, c)), Q(ix(0, j, 1))] + base)
                F.append([Q(ix(1, j, a)), Q(ix(1, j + 1, a)), Q(ix(2, j, c)), Q(ix(2, j + 1, c)), Q(ix(0, j + 1, 0))] + base)
    return F

def drup_to_steps(F, proof):
    """RUP hints for each added lemma (deletions honoured). Returns steps [(id, lits, hints)] ending with []."""
    clauses = {i + 1: list(c) for i, c in enumerate(F)}
    alive = set(clauses)
    by_key = {}
    for i, c in clauses.items(): by_key.setdefault(tuple(sorted(c)), []).append(i)
    nid = len(F)
    steps = []
    for line in proof:
        t = line.split()
        if not t: continue
        if t[0] == 'd':
            c = tuple(sorted(int(x) for x in t[1:-1]))
            ids = by_key.get(c)
            if ids:
                i = ids.pop(); alive.discard(i)
            continue
        lits = [int(x) for x in t[:-1]]
        hints = rup(clauses, alive, lits)
        if hints is None:
            continue  # not RUP (should not happen for CaDiCaL DRUP); skip lemma
        nid += 1
        clauses[nid] = lits; alive.add(nid)
        by_key.setdefault(tuple(sorted(lits)), []).append(nid)
        steps.append((nid, lits, hints))
        if not lits: break
    return steps, len(F), clauses

def rup(clauses, alive, lits):
    val = {}
    for l in lits: val[-l] = True; val[l] = False
    reason = {}; order = []
    changed = True
    ids = sorted(alive)
    while changed:
        changed = False
        for i in ids:
            c = clauses[i]
            unk = None; sat = False; nunk = 0
            for l in c:
                v = val.get(l)
                if v is True: sat = True; break
                if v is None:
                    nunk += 1; unk = l
                    if nunk > 1: break
            if sat or nunk > 1: continue
            if nunk == 0:
                # conflict: collect needed implications
                need = set(); stack = [l for l in c]
                seen = set()
                while stack:
                    l = stack.pop(); v = -l
                    if v in reason and v not in seen:
                        seen.add(v); need.add(reason[v])
                        stack += [x for x in clauses[reason[v]] if x != v]
                hs = [r for r in order if r in need]
                return hs + [i]
            val[unk] = True; val[-unk] = False
            reason[unk] = i; order.append(i); changed = True
    return None

def emit(T, K, gates, steps, m, clauses, mod, F):
    def lit(x): return 2 * x if x > 0 else 2 * (-x) + 1
    # trim
    adds = {s[0]: s for s in steps}
    need = {steps[-1][0]}; stack = [steps[-1][0]]
    while stack:
        for h in adds[stack.pop()][2]:
            if h > m and h not in need: need.add(h); stack.append(h)
    steps = [s for s in steps if s[0] in need]
    cl = {i: [lit(x) for x in c] for i, c in clauses.items()}
    neg = lambda l: l ^ 1
    new = []
    for i, lits, hints in steps:
        Fs = set(lit(x) for x in lits); hout = []; ok = False
        for h in hints:
            U = set(cl[h]) - Fs
            if not U:
                hout.append(h); ok = True; break
            assert len(U) == 1, (i, h, U)
            u = next(iter(U)); hout += [h, u]; Fs.add(neg(u))
        assert ok
        new.append((i, [lit(x) for x in lits], hout))
    steps = new
    uses = Counter(h for _, _, hs in steps for h in hs[0::2])
    key = {}
    for h in sorted(h for h in uses if h <= m): key[h] = len(key)
    for i, _, _ in steps: key[i] = len(key)
    fk = [key[i + 1] + 1 if i + 1 in key else 0 for i in range(m)]
    def steptoks(s):
        i, lits, hs = s
        return [key[i]] + lits + [0] + [key[x] if j % 2 == 0 else x for j, x in enumerate(hs)]
    alltoks = [t for s in steps for t in steptoks(s)]
    W = max(max(alltoks), max(fk)).bit_length()
    Kp = 1024 // W
    def pack(ts):
        ws = []
        for k in range(0, len(ts), Kp):
            w = 1
            for t in reversed(ts[k:k + Kp]): w = (w << W) | t
            ws.append(w)
        return ws
    hexl = lambda ws: '[\n' + ',\n'.join(hex(w) for w in ws) + ']'
    ns = f"PEqualNP.Outside.{mod}"
    fexp = f"(fun x : Fin 4 → Bool => ({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))"
    G = "PEqualNP.CircuitLowerBounds"
    circ = ", ".join(f"⟨{G}.GateOp.{o}, [{a}, {b}]⟩" for o, (a, b) in gates)
    S = K - 1
    out = f"""import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

-- Shape of the accepted V_meta_9726__k5 (same repository, Apache-2.0). The certificate is a CaDiCaL proof with
-- RUP hints for LinkN.enc2 8 {S} on the 16 rows (inputs x0..x3 and their negations), checked by checkW.

namespace {ns}
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

def C : {G}.Circuit := ⟨[{circ}], {8 + K - 1}⟩

def rows : List ℕ := [{', '.join(map(str, ROWS))}]

def gg (r : ℕ) : Bool := ({T} : ℕ).testBit (r % 16)

def F : List (List ℕ) := enc2 8 {S} gg rows

def kw : List Nat := {hexl(pack(fk))}

noncomputable def kk : List Nat := unpack {W} kw

def pw : List Nat := {hexl(pack(alltoks))}

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem refuted : ¬ FormulaSat F :=
  checkW_sound F kk {W} pw (by decide +kernel)

def litRow (r : ℕ) : ℕ := r + 16 * (15 - r)

theorem litRow_eq : ∀ x : Fin 4 → Bool,
    (List.ofFn fun i : Fin 8 => (litRow (PEqualNP.MetaComplexity.tableIndex x)).testBit i) =
      List.ofFn x ++ List.ofFn fun i => !x i := by decide +kernel

theorem litRow_val : ∀ x : Fin 4 → Bool, gg (litRow (PEqualNP.MetaComplexity.tableIndex x)) = ({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by decide +kernel

theorem litRow_all : ∀ r ∈ rows, ∃ x : Fin 4 → Bool, litRow (PEqualNP.MetaComplexity.tableIndex x) = r := by decide +kernel

theorem lower (t : ℕ) (h : PEqualNP.Represents.HasLitSize 4 {fexp} t) : {K} ≤ t := by
  by_contra hlt
  obtain ⟨D, hD, hs, hr⟩ := h
  have hF : PEqualNP.MetaComplexity.FanInTwo D := fun g hg => by
    obtain ⟨h1, h2⟩ := hD g hg
    exact ⟨by rcases h1 with h | h <;> simp_all, h2⟩
  have hv := valid_ofCirc 8 {S} gg (· ∈ rows) D hF (by have h0 : D.gates.length ≤ t := hs; omega) (fun r hm => by
    obtain ⟨x, rfl⟩ := litRow_all r hm
    show D.eval (List.ofFn fun i : Fin 8 => (litRow (PEqualNP.MetaComplexity.tableIndex x)).testBit i) = _
    rw [litRow_eq, hr, litRow_val])
  obtain ⟨M, hM, hnf, hlx⟩ := exists_nf2 ⟨_, hv⟩
  exact refuted ⟨val 8 {S} M, enc2_sat (by decide) hM hnf hlx⟩

end {ns}

theorem {ns} : PEqualNP.Represents.HasLitSize 4 {fexp} {K} ∧
  ∀ t : ℕ, PEqualNP.Represents.HasLitSize 4 {fexp} t → {K} ≤ t :=
  ⟨⟨{ns}.C, by simp [{ns}.C, PEqualNP.MetaComplexity.Monotone2], by decide, by decide +kernel⟩, {ns}.lower⟩
"""
    return out

def main():
    T, kmax, gid, outp = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
    K, gates = upper(T, kmax)
    if K is None: print("NONE upper"); return
    if K == 1: print("K1 not handled"); return
    F = cnf(T, K - 1)
    s = Cadical153(bootstrap_with=F, with_proof=True)
    if s.solve(): print("NONE lower-SAT", K); return
    steps, m, clauses = drup_to_steps(F, s.get_proof())
    if not steps or steps[-1][1]: print("NONE no-empty"); return
    mod = f"V_{gid.replace('L-','').replace('-','_')}__k{K}"
    open(outp, "w").write(emit(T, K, gates, steps, m, clauses, mod, F))
    print(K, mod, len(steps))

if __name__ == "__main__":
    main()
