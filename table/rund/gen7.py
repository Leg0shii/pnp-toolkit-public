"""gen7.py T KMAX GID out_dir : value step `HasCircuitSize 4 (table T) K ∧ ∀ t, ... → K ≤ t` (AND/OR/NOT, fan-in
two, every gate counted) with the live-state RunD checker of the accepted V_meta_9945__k9 (same repository,
Apache-2.0): its generic part is copied verbatim (generic_body.lean), the 4-input bridge is 9945's lower_to_circuit
with 4 inputs, and the data is one exhaustive table of live states (no slices, cuts or symmetries needed on 4 inputs).

Wires are 256-bit words of period 16 (bit r = value on input row r % 16), so the domain is mask256 and the roots are
the first four xs256 words, exactly as in 9945. Upper half: an exact-size circuit from circsat2 (as vcirc.py).
Prints `K module path bytes` or `NONE reason`."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
import circsat2, vcirc

M256 = (1 << 256) - 1
REP = sum(1 << (16 * k) for k in range(16))          # 0x0001...0001: w16 * REP repeats w16 sixteen times
XS4 = [0xaaaa * REP, 0xcccc * REP, 0xf0f0 * REP, 0xff00 * REP]
P127 = 170141183460469231731687303715884105727
M128 = (1 << 128) - 1


def hw256(seed, w):
    """Exact mirror of the Lean hw256 in generic_body.lean (eight 32-bit lanes)."""
    K = (2654435761, 2246822519, 3266489917, 668265263, 374761393, 1274126177, 2869860233, 1640531527)
    x = sum((((w >> (32 * i)) & 0xffffffff) ^ seed) * K[i] for i in range(8)) & 0xffffffff
    y = ((x ^ (x >> 16)) * 2246822519) & 0xffffffff
    return ((y ^ (y >> 13)) * 3266489917) & 0xffffffff


def hk(seed, zs):
    return sum(hw256(seed, w) for w in zs) & 0xffffffff


def neg(a):
    return (a ^ M256) & M256


def succ(ws, slack, dm=M256):
    """Successor lists of the Lean nextD dm slack ws (duplicates possible)."""
    out = []
    for a in ws:
        ra = list(ws); ra.remove(a)
        if slack >= 1:
            w = neg(a) & dm
            if w != 0 and w != dm and w not in ws:
                out.append([w] + ra)
                if slack >= 2:
                    out.append([w, a] + ra)
        for b in ra:
            if a <= b:
                r = list(ra); r.remove(b)
                for conj in (False, True):
                    w = ((a & b) if conj else (a | b)) & dm
                    if w != 0 and w != dm and w not in ws:
                        out.append([w] + r)
                        if slack >= 1:
                            out.append([w, a] + r); out.append([w, b] + r)
                        if slack >= 2:
                            out.append([w, a, b] + r)
    return out


def covers(pairs, s, ws):
    bit = lambda w, i: (w >> i) & 1
    if len(ws) == s + 1:
        return all(any(not bit(w, p1) and bit(w, p2) for w in ws) for p1, p2 in pairs)
    return all(any(bit(w, p1) != bit(w, p2) for w in ws) for p1, p2 in pairs)


def search(T, cap):
    """Level tables S[s] (sets of sorted wire tuples). None if a circuit of <= cap gates exists."""
    Y = (T & 0xffff) * REP
    pairs = [(p1, p2) for p1 in range(16) for p2 in range(16) if not (Y >> p1) & 1 and (Y >> p2) & 1]
    S = {s: set() for s in range(cap + 1)}
    root = tuple(sorted(XS4))
    for s in range(len(root) - 1, cap + 1):
        S[s].add(root)
    for s in range(cap, 0, -1):
        for st in list(S[s]):
            for z in succ(list(st), s + 1 - len(st)):
                if covers(pairs, s - 1, z):
                    S[s - 1].add(tuple(sorted(z)))
    if (Y,) in S[0]:
        return None
    return S, pairs, Y


def essential(T):
    return all(any(((T >> r) & 1) != ((T >> (r ^ (1 << i))) & 1) for r in range(16)) for i in range(4))


def wire(w):
    assert w == (w & 0xffff) * REP
    return f"E 0x{w & 0xffff:x}"


def emit_lower(T, K, S, pairs, Y):
    cap = K - 1
    levels = {s: sorted(S[s]) for s in range(cap + 1)}
    seed = 0
    for s, L in levels.items():
        hs = [hk(seed, st) for st in L]
        assert len(set(hs)) == len(hs), "hash collision at level %d" % s
    o = []
    o.append("def E (w : Nat) : Nat := w * 0x" + format(REP, "x"))
    o.append("def xs4 : List Nat := [" + ", ".join("0x" + format(x, "x") for x in XS4) + "]")
    o.append("def pt4 (r : Nat) : Fin 4 → Bool := fun i => r.testBit i.val")
    o.append(BRIDGE)
    o.append("def dom : Nat := mask256")
    o.append(f"def goal : Nat := E 0x{T & 0xffff:x}")
    o.append("def roots : List Nat := xs4")
    o.append("")
    o.append("namespace S")
    o.append("def pairsG : List (Nat × Nat) := [" + ", ".join(f"({a}, {b})" for a, b in pairs) + "]")
    o.append("def r1sG : List Nat := [" + ", ".join(str(a) for a, _ in pairs) + "]")
    o.append("def r2sG : List Nat := [" + ", ".join(str(b) for _, b in pairs) + "]")
    o.append(f"def mpG : Nat := 0x{(1 << len(pairs)) - 1:x}")
    o.append("def pool6G : List Nat := []")
    o.append("def xsM : List Nat := roots.map (· &&& dom)")
    o.append("def goalM : Nat := goal &&& dom")
    for s, L in levels.items():
        o.append(f"def lev{s} : List (List Nat) := [" + ",\n  ".join("[" + ", ".join(wire(w) for w in st) + "]" for st in L) + "]")
        o.append(f"def hsh{s} : List Nat := [" + ", ".join(str(hk(seed, st)) for st in L) + "]")
    o.append("def lev : Nat → List (List Nat)\n" + "\n".join(f"  | {s} => lev{s}" for s in levels) + "\n  | _ => []")
    o.append("def hsh : Nat → List Nat\n" + "\n".join(f"  | {s} => hsh{s}" for s in levels) + "\n  | _ => []")
    o.append(SECTION.replace("@CAP@", str(cap)).replace("@K@", str(K)))
    for s in range(cap + 1):
        n = len(levels[s])
        if n == 0:
            o.append(f"theorem z{s} : ∀ i, 0 ≤ i → i < NN {s} → Z {s} i = true :=\n  fun i _ hi => absurd hi (Nat.not_lt_zero i)")
        else:
            o.append("set_option maxRecDepth 40000 in\nset_option maxHeartbeats 0 in\n"
                     f"theorem z{s} : ∀ i, 0 ≤ i → i < NN {s} → Z {s} i = true :=\n"
                     f"  span_ok (by decide +kernel : span (Z {s}) (NN {s}) 0 = true)")
    o.append(f"theorem checked (s : Nat) (hs : s ≤ {cap}) : ∀ i < NN s, Z s i = true := by\n  interval_cases s\n" +
             "\n".join(f"  · exact fun i hi => z{s} i (Nat.zero_le i) hi" for s in range(cap + 1)))
    o.append(TAIL.replace("@CAP@", str(cap)).replace("@K@", str(K)).replace("@NROOT@", str(cap - 2)))
    return "\n".join(o)


BRIDGE = r"""
theorem xs4_bits : ∀ r : Fin 256, xs4.map (·.testBit r.val) = List.ofFn (pt4 r.val) := by
  decide +kernel

-- 9945's lower_to_circuit with 4 inputs (rows r < 256 read input i as bit i of r, period 16)
theorem lower_to_circuit4 (f : (Fin 4 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt4 r.val))
    (hlow : Lower mask256 xs4 T lb) :
    ∀ t : ℕ, HasCircuitSize 4 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs4, Avail mask256 xs4 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs4 hfan 0 xs4 xs4 rfl hsup0
  have hout : (execN C.gates xs4).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs4 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs4_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs4).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs4).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs4)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt4 r))).getD C.output false = f (pt4 r) := hev (pt4 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs4).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs4).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega
"""

SECTION = r"""def SS (s j : Nat) : List Nat := (lev s).getD j []
def SD (s j : Nat) : List (Nat × Nat × Nat) := (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w))
theorem SD_eq (s j : Nat) : SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := rfl
def NN (s : Nat) : Nat := (lev s).length
def htAt (s i : Nat) : Nat := (hsh s).getD i 0
def findH (h : Nat) : List Nat → Nat
  | [] => 0
  | x :: t => if x == h then 0 else findH h t + 1
def idxH (s h : Nat) : Nat := findH h (hsh s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def cutHitH (_s _h : Nat) (_ws : List Nat) : Bool := false
def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws
theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom goalM u ys := by
  simp [cutHitH] at h
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom goalM u ys := cutHitH_sound h
def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom goalM u ys) : RunD dom goalM u (ori ys) := h
def Z (s : Nat) := bar dom goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s"""

TAIL = r"""def RootG (s : Nat) : Bool :=
  scr dom goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG @NROOT@ 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ @CAP@) (h : RunD dom goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom roots goal @K@ := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom goal := by
    have h0 : isConstB dom goal = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S"""


def generate(T, kmax, gid, out_dir):
    if not essential(T):
        return None, "not all 4 inputs essential"
    K, gates = vcirc.upper(T, kmax)
    if K is None:
        return None, "no circuit <= %d" % kmax
    if not vcirc.replay(T, gates):
        return None, "replay failed"
    r = search(T, K - 1)
    if r is None:
        return None, "search found a circuit of %d gates (upper not minimal?)" % (K - 1)
    S, pairs, Y = r
    mod = f"V_{gid.replace('L-', '').replace('-', '_')}__k{K}"
    ns = f"PEqualNP.Outside.{mod}"
    imports = open(os.path.join(HERE, "generic_imports.lean")).read().rstrip("\n")
    body = open(os.path.join(HERE, "generic_body.lean")).read().rstrip("\n")
    up = vcirc.upper_block(T, K, gates).replace("def w :", "def wit :").replace("FanInTwo w", "FanInTwo wit") \
        .replace("simp only [w,", "simp only [wit,").replace("⟨w, fint", "⟨wit, fint")
    txt = f"""{imports}

-- The live-state checker (RunD, bar, nextD, the circuit bridge) is the generic part of the accepted
-- V_meta_9945__k9 (same repository, Apache-2.0), copied unchanged; lower_to_circuit4 is its lower_to_circuit
-- with 4 inputs. The state tables below are new: an exhaustive search over live wire sets of {K - 1} gates.
namespace {ns}

{body}

{emit_lower(T, K, S, pairs, Y)}

def fG : (Fin 4 → Bool) → Bool := {vcirc.fexp(T)}

set_option maxRecDepth 40000 in
theorem hT4 : ∀ r : Fin 256, goal.testBit r.val = fG (pt4 r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, HasCircuitSize 4 {vcirc.fexp(T)} t → {K} ≤ t :=
  lower_to_circuit4 fG goal {K} hT4 S.noCircuit

{up}
end {ns}

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
{vcirc.final(mod, T, K)}"""
    path = os.path.join(out_dir, mod + ".lean")
    if len(txt.encode()) > 524288:
        return None, "oversize %d" % len(txt.encode())
    open(path, "w").write(txt)
    return path, (K, mod, len(txt.encode()))


if __name__ == "__main__":
    T, kmax, gid, od = int(sys.argv[1], 0), int(sys.argv[2]), sys.argv[3], sys.argv[4]
    p, info = generate(T, kmax, gid, od)
    print(*(info if p else ("NONE", info)), p or "")
