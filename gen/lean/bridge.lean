def layL : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, x => Nat.bit (x.testBit p) (layL ps x)

theorem layL_tb : ∀ (ps : List ℕ) (x i : ℕ),
    (layL ps x).testBit i = (decide (i < ps.length) && x.testBit (ps.getD i 0)) := by
  intro ps
  induction ps with
  | nil => intro x i; simp [layL]
  | cons p ps ih =>
    intro x i
    cases i with
    | zero => simp [layL]
    | succ i => simp [layL, Nat.testBit_bit_succ, ih]

theorem layL_and (ps : List ℕ) (u v : ℕ) : layL ps (u &&& v) = layL ps u &&& layL ps v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, layL_tb, layL_tb, layL_tb, Nat.testBit_and]
  cases decide (i < ps.length) <;> simp

theorem layL_or (ps : List ℕ) (u v : ℕ) : layL ps (u ||| v) = layL ps u ||| layL ps v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, layL_tb, layL_tb, layL_tb, Nat.testBit_or]
  cases decide (i < ps.length) <;> simp

theorem layL_lt : ∀ (ps : List ℕ) (x : ℕ), layL ps x < 2 ^ ps.length := by
  intro ps
  induction ps with
  | nil => intro x; simp [layL]
  | cons p ps ih =>
    intro x
    have h := ih x
    show Nat.bit (x.testBit p) (layL ps x) < 2 ^ (ps.length + 1)
    rw [Nat.bit_val, Nat.pow_succ]
    cases x.testBit p <;> simp <;> omega

def psL : List ℕ := @@PS@@

def lay (x : BitVec @@ROWS@@) : ℕ := layL psL x.toNat

def baseW : List (BitVec @@ROWS@@) := @@BASEW@@

def baseS : List (BitVec @@ROWS@@) := 0 :: @@ONES@@ :: baseW

theorem baseW_sub {y : BitVec @@ROWS@@} (h : y ∈ baseW) : y ∈ baseS :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem zero_mem : (0 : BitVec @@ROWS@@) ∈ baseS := by
  unfold baseS; simp

theorem ones_mem : @@ONES@@ ∈ baseS := by
  unfold baseS; simp

theorem lay_and (u v : BitVec @@ROWS@@) : lay (u &&& v) = lay u &&& lay v := by
  unfold lay
  rw [BitVec.toNat_and, layL_and]

theorem lay_or (u v : BitVec @@ROWS@@) : lay (u ||| v) = lay u ||| lay v := by
  unfold lay
  rw [BitVec.toNat_or, layL_or]

theorem lay_lt (x : BitVec @@ROWS@@) : lay x < @@POW@@ := by
  have h := layL_lt psL x.toNat
  have e : psL.length = @@ROWS@@ := rfl
  rw [e] at h
  have e2 : (2 : ℕ) ^ @@ROWS@@ = @@POW@@ := by norm_num
  rw [e2] at h
  exact h

theorem lay_base_all : (baseS.all fun u => decide (lay u ∈ base12)) = true := by decide +kernel

theorem lay_base : ∀ u ∈ baseS, lay u ∈ base12 :=
  fun u hu => of_decide_eq_true (List.all_eq_true.mp lay_base_all u hu)

theorem lay_target : lay @@TARGETS@@ = @@TG@@ := by decide +kernel

theorem free_key (t : List (BitVec @@ROWS@@))
    (h : ∀ (j : ℕ) (hj : j < t.length), ∃ u ∈ baseS ++ t.take j, ∃ v ∈ baseS ++ t.take j,
      t[j] = u &&& v ∨ t[j] = u ||| v) :
    ∀ k, k ≤ t.length → ∃ s : List ℕ, Tr false s ∧ s.length ≤ k ∧
      ∀ x ∈ t.take k, lay x ∈ base12 ++ s := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨[], Tr.nil, le_rfl, fun x hx => by simp at hx⟩
  | succ k ih =>
    intro hk
    obtain ⟨s, hs, hl, hm⟩ := ih (by omega)
    have hk' : k < t.length := by omega
    obtain ⟨u, hu, v, hv, hop⟩ := h k hk'
    have hmem : ∀ y ∈ baseS ++ t.take k, lay y ∈ base12 ++ s := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact List.mem_append_left _ (lay_base y hy)
      · exact hm y hy
    have hop' : lay t[k] = lay u &&& lay v ∨ lay t[k] = lay u ||| lay v := by
      rcases hop with e | e
      · left; rw [e, lay_and]
      · right; rw [e, lay_or]
    have htk : t.take (k + 1) = t.take k ++ [t[k]] := by
      rw [List.take_succ_eq_append_getElem hk']
    by_cases hin : lay t[k] ∈ base12 ++ s
    · refine ⟨s, hs, by omega, ?_⟩
      intro x hx
      rw [htk] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hm x hx
      · rw [List.mem_singleton.mp hx]; exact hin
    · refine ⟨s ++ [lay t[k]], ?_, by simp; omega, ?_⟩
      · refine Tr.snoc s _ hs (lay_lt _) ?_ ⟨lay u, hmem u hu, lay v, hmem v hv, hop'⟩
        intro d hd
        show Nat.beq _ d = false
        rw [beq_false_iff]
        intro he
        exact hin (he ▸ hd)
      · intro x hx
        rw [htk] at hx
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp (hm x hx) with h1 | h1
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_append_left _ h1)
        · rw [List.mem_singleton.mp hx]
          exact List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))

theorem free_main (hc : NoStartH false @@N@@) (t : List (BitVec @@ROWS@@))
    (h : ∀ (j : ℕ) (hj : j < t.length), ∃ u ∈ baseS ++ t.take j, ∃ v ∈ baseS ++ t.take j,
      t[j] = u &&& v ∨ t[j] = u ||| v)
    (ht : @@TARGETS@@ ∈ t) : @@N@@ + 1 ≤ t.length := by
  by_contra hlt
  obtain ⟨s, hs, hl, hm⟩ := free_key t h t.length le_rfl
  have h1 := hm @@TARGETS@@ (by rw [List.take_length]; exact ht)
  rw [lay_target] at h1
  rcases List.mem_append.mp h1 with h2 | h2
  · exact absurd h2 (by decide)
  · exact no_trace hc hs (by omega) h2
