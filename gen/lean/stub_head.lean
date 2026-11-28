@@IMPORTS@@

namespace PEqualNP.Outside.L_meta_3420

def blk (m : Bool) (w d : ℕ) : Bool := cond m false (Nat.beq w d)

def base10 : List ℕ :=
  @@BASE10@@

def base12 : List ℕ := 0 :: @@ONES@@ :: base10

theorem beq_false_iff (x u : ℕ) : Nat.beq x u = false ↔ x ≠ u := by
  constructor
  · intro h he
    rw [he, Nat.beq_refl] at h
    exact Bool.noConfusion h
  · intro h
    cases hb : Nat.beq x u
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

inductive Tr (m : Bool) : List ℕ → Prop
  | nil : Tr m []
  | snoc (s : List ℕ) (w : ℕ) : Tr m s → w < @@POW@@ →
      (∀ d ∈ base12 ++ s, blk m w d = false) →
      (∃ u ∈ base12 ++ s, ∃ v ∈ base12 ++ s, w = u &&& v ∨ w = u ||| v) → Tr m (s ++ [w])

theorem Tr.bound {m : Bool} {s : List ℕ} (h : Tr m s) : ∀ x ∈ s, x < @@POW@@ := by
  induction h with
  | nil => intro x hx; simp at hx
  | snoc s w _ hw _ _ ih =>
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih x hx
    · rw [List.mem_singleton.mp hx]; exact hw

theorem base12_lt : ∀ x ∈ base12, x < @@POW@@ := by decide

def NoStartH (m : Bool) (n : ℕ) : Prop := ∀ s : List ℕ, Tr m s → s.length ≤ n → @@TG@@ ∉ s

theorem no_trace {m : Bool} {n : ℕ} (h : NoStartH m n) {s : List ℕ}
    (hs : Tr m s) (hlen : s.length ≤ n) : @@TG@@ ∉ s := h s hs hlen

