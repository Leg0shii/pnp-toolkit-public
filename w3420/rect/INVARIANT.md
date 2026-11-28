# Reach -> valid labelling: the invariant, as proved in rect/ClassPartA.lean (compiles, generic in m)

Cells are (e, i), e < 12 an edge row, i >= 12 an independent row.  Pc x e i := x.testBit e = true ∧ x.testBit i = false.
IsRect2 S := ∀ e i e' i', S e i → S e' i' → S e i'.

## Invariant (structure KS D j f env c Pi), D = live Finset, j = width
  own  : ∀ e < 12, ∀ i ≥ 12, f e i ∈ D ∧ env (f e i) e i          (f = owner of the cell; A_x = f⁻¹(x))
  envR : ∀ x ∈ D, IsRect2 (env x)
  envP : ∀ x ∈ D, env x ⊆ Pc x
  s1   : ∀ x ≠ y ∈ D, c x = c y → env x ∩ env y = ∅
  s2   : ∀ x ∈ D, 1 ≤ c x → env x ⊆ Pi (c x)
  piR  : ∀ n, IsRect2 (Pi n)
  s3   : ∀ n ≥ 1, Pi n e i → ∃ y ∈ D, 1 ≤ c y ≤ n ∧ Pc y e i
  lab  : ∀ x ∈ D, c x ≤ j
Theorem Reach.ks : Reach m D k → ∃ j f env c Pi, KS D j f env c Pi ∧ j + D.card ≤ k + 1.

## Proof (induction on Reach; the step case is split in two lemmas instead of the 4 keep cases of the notes)
Facts from the step: w ∉ D (blk_refl), u ≠ v, w ≠ u, v; D' = insert w (filter); u ∈ D' ↔ ka = true, v ∈ D' ↔ kb = true;
|D| ≤ |filter| + (2 - ka - kb)  (size_lb2).
1. KS.promote (x ∈ D'): same f; env x := Pc x; c x := 1, other positive labels +1 (shiftL); Pi 1 := Pc x,
   Pi (n+1) := old Pi n.  Width j + 1.  Applied to u if ka, then to v if kb (ks_prom).
   Afterwards a kept operand x satisfies  Prom env c w x := Pc x ⊆ env x ∧ 1 ≤ c x ∧ (1 ≤ c w → c x ≤ c w).
2. KS.step (labels and Pi unchanged, width unchanged), with the split cc e i : Bool
   (AND: cc = !(u.testBit i); OR: cc = u.testBit e; facts: Pc w ∧ cc → Pc u, Pc w ∧ ¬cc → Pc v,
   cc e i = b → cc e' i' = b → cc e i' = b):
     f2 e i  := if f e i = w then (if cc e i then u else v) else f e i
     c2 x    := if x ∈ D' then c x else c w
     env2 x  := env x                                   if x ∈ D'   (kept operands keep env = Pc x)
                env w ∩ {cc = true}  (x = u) / env w ∩ {cc = false} (x = v)   if x ∉ D'
   s3 uses Prom for kept operands (their label is in [1, c w]), s1 uses w ∉ D.
3. Width: j' + ka + kb + |D| ≤ j' + |D'| + 1 ≤ k + 2.

## Mask form (MS l j Env c PiM, cell q = 12 e + (i - 12) < 144) and the statement for the checker
KS.toMS converts (Env x q := q < 144 ∧ env x (q/12) (12 + q%12); Pc → (rectW x).testBit q by rectW_tb).
MS.priv_env: priv T (rectW y) ⊆ Env y for y ∈ l, T = tw (l.map rectW) 0 0  (private cell is owned by y; Env y is a rectangle).

def ValidLab (l : List ℕ) (K : ℕ) (c : ℕ → ℕ) : Prop :=          -- T := tw (l.map rectW) 0 0, h x := priv T (rectW x)
  (∀ x ∈ l, c x ≤ K) ∧
  (∀ x ∈ l, ∀ y ∈ l, x ≠ y → c x = c y → Nat.land (h x) (h y) = 0) ∧
  (∀ i U, 1 ≤ i → (∀ q, U.testBit q = true → ∃ x ∈ l, c x = i ∧ (h x).testBit q = true) →
     ∀ q, (hull U).testBit q = true → ∃ y ∈ l, 1 ≤ c y ∧ c y ≤ i ∧ (rectW y).testBit q = true) ∧
  (∀ x ∈ l, ∀ q, (h x).testBit q = true → (rectW x).testBit q = true)
theorem reach_validLab {m} {l k} : l.Nodup → Reach m l.toFinset k → ∃ c, ValidLab l (Nat.sub (Nat.succ k) l.length) c
Labels are defined on ALL words of l (free words included; their label is simply ignored by the rule), and the cover
in the third clause uses only words labelled 1..i (stronger than the rule, whose cover set also has the free words).

## Already proved on top of it (rect/ClassPartB.lean): an own implementation of the full class rule
classR / classR' (raw recursors) with `classR'_ok (m) : PruneOK m classR'`, and `classRO ord` for any vertex order
that is a permutation.  Same Boolean as cert/spec.py (all 69,448 duplicate-free vectors through class_rule.py;
363 vectors directly in Lean).  How the completeness of the search is proved there (goR_sound): follow c; invariant
per class n: U_n ⊆ ∪ Env y (y labelled so far, c y = n), Q_n ⊇ rectW y for those y; base ⊇ rectW y for every
word not labelled so far; then hull U_n ⊆ PiM n ⊆ ∪ rectW y (1 ≤ c y ≤ n) ⊆ base ∪ Q_1 ∪ .. ∪ Q_n.
