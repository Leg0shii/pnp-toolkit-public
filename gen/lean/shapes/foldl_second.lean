def inputsW : List (BitVec @@ROWS@@) := @@INPUTSW@@

def stepF : List (BitVec @@ROWS@@) → Bool × ℕ × ℕ → List (BitVec @@ROWS@@) :=
  fun x7 x8 => x7 ++ [if x8.1 = Bool.true then x7.getD x8.2.1 0 ||| x7.getD x8.2.2 0
    else x7.getD x8.2.1 0 &&& x7.getD x8.2.2 0]

def g1 : BitVec @@ROWS@@ := inputsW.getD @@A0@@ 0 ||| inputsW.getD @@A1@@ 0

theorem base_eq : inputsW ++ [g1] = baseW := by decide +kernel

theorem allOnes_eq : BitVec.allOnes @@ROWS@@ = @@ONES@@ := by decide +kernel

theorem getD_mem (l : List (BitVec @@ROWS@@)) (i : ℕ) : l.getD i 0 ∈ (0 : BitVec @@ROWS@@) :: l := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simp
  | some a =>
    have := List.mem_of_getElem? h
    simp [this]

theorem inputs_sub {y : BitVec @@ROWS@@} (h : y ∈ (0 : BitVec @@ROWS@@) :: inputsW) : y ∈ baseS := by
  rcases List.mem_cons.mp h with h | h
  · rw [h]; exact zero_mem
  · apply baseW_sub
    rw [← base_eq]
    exact List.mem_append_left _ h

theorem g1_mem : g1 ∈ baseS := by
  apply baseW_sub
  rw [← base_eq]
  exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

theorem fold_trace : ∀ (x2 : List (Bool × ℕ × ℕ)) (S : List (BitVec @@ROWS@@)),
    ∃ t : List (BitVec @@ROWS@@), List.foldl stepF S x2 = S ++ t ∧ t.length = x2.length ∧
      ∀ (j : ℕ) (hj : j < t.length), ∃ u ∈ (0 :: S) ++ t.take j, ∃ v ∈ (0 :: S) ++ t.take j,
        t[j] = u &&& v ∨ t[j] = u ||| v := by
  intro x2
  induction x2 with
  | nil =>
    intro S
    exact ⟨[], by simp, rfl, fun j hj => absurd hj (by simp)⟩
  | cons a x2 ih =>
    intro S
    have hw : ∃ w, stepF S a = S ++ [w] ∧ ∃ u ∈ (0 : BitVec @@ROWS@@) :: S,
        ∃ v ∈ (0 : BitVec @@ROWS@@) :: S, w = u &&& v ∨ w = u ||| v := by
      refine ⟨if a.1 = Bool.true then S.getD a.2.1 0 ||| S.getD a.2.2 0
        else S.getD a.2.1 0 &&& S.getD a.2.2 0, rfl, S.getD a.2.1 0, getD_mem S a.2.1,
        S.getD a.2.2 0, getD_mem S a.2.2, ?_⟩
      by_cases hb : a.1 = Bool.true
      · rw [if_pos hb]; exact Or.inr rfl
      · rw [if_neg hb]; exact Or.inl rfl
    obtain ⟨w, hw1, u0, hu0, v0, hv0, hop0⟩ := hw
    obtain ⟨t, h1, h2, h3⟩ := ih (S ++ [w])
    refine ⟨w :: t, ?_, ?_, ?_⟩
    · show List.foldl stepF (stepF S a) x2 = S ++ w :: t
      rw [hw1, h1, List.append_assoc]
      rfl
    · rw [List.length_cons, List.length_cons, h2]
    · intro j hj
      cases j with
      | zero => exact ⟨u0, List.mem_append_left _ hu0, v0, List.mem_append_left _ hv0, hop0⟩
      | succ j =>
        have hj' : j < t.length := by
          rw [List.length_cons] at hj
          omega
        obtain ⟨u, hu, v, hv, hop⟩ := h3 j hj'
        have lift : ∀ y, y ∈ (0 :: (S ++ [w])) ++ t.take j → y ∈ (0 :: S) ++ (w :: t).take (j + 1) := by
          intro y hy
          simp only [List.take_succ_cons, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false] at hy ⊢
          tauto
        exact ⟨u, lift u hu, v, lift v hv, hop⟩

theorem shape_gen (hc : NoStartH false @@N@@) (IN : List (BitVec @@ROWS@@))
    (F : List (BitVec @@ROWS@@) → Bool × ℕ × ℕ → List (BitVec @@ROWS@@)) (TG : BitVec @@ROWS@@)
    (hIN : IN = inputsW) (hF : F = stepF) (hT : TG = @@TARGETS@@) :
    ∀ (x1 : Fin @@NIN@@) (x2 : List (Bool × ℕ × ℕ)) (x3 : ℕ),
      (List.foldl F ((0 : BitVec @@ROWS@@) :: BitVec.allOnes @@ROWS@@ ::
        (IN ++ [IN.getD @@A0@@ 0 ||| IN.getD @@A1@@ 0,
          (IN.getD @@A0@@ 0 ||| IN.getD @@A1@@ 0) ||| IN.getD (↑x1) 0])) x2).getD x3 0 = TG →
      @@N@@ ≤ x2.length := by
  subst hIN hF hT
  intro x1 x2 x3 h
  obtain ⟨t, h1, h2, h3⟩ := fold_trace x2 ((0 : BitVec @@ROWS@@) :: BitVec.allOnes @@ROWS@@ ::
    (inputsW ++ [g1, g1 ||| inputsW.getD (↑x1) 0]))
  have hS : ∀ y ∈ (0 : BitVec @@ROWS@@) :: (0 : BitVec @@ROWS@@) :: BitVec.allOnes @@ROWS@@ ::
      (inputsW ++ [g1, g1 ||| inputsW.getD (↑x1) 0]),
      y ∈ baseS ∨ y = g1 ||| inputsW.getD (↑x1) 0 := by
    intro y hy
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hy
    rcases hy with hy | hy | hy | hy | hy | hy
    · left; rw [hy]; exact zero_mem
    · left; rw [hy]; exact zero_mem
    · left; rw [hy, allOnes_eq]; exact ones_mem
    · left; exact inputs_sub (List.mem_cons_of_mem _ hy)
    · left; rw [hy]; exact g1_mem
    · right; exact hy
  have lift : ∀ (j : ℕ) (y : BitVec @@ROWS@@),
      y ∈ ((0 : BitVec @@ROWS@@) :: (0 : BitVec @@ROWS@@) :: BitVec.allOnes @@ROWS@@ ::
        (inputsW ++ [g1, g1 ||| inputsW.getD (↑x1) 0])) ++ t.take j →
      y ∈ baseS ++ ((g1 ||| inputsW.getD (↑x1) 0) :: t).take (j + 1) := by
    intro j y hy
    rw [List.take_succ_cons]
    rcases List.mem_append.mp hy with hy | hy
    · rcases hS y hy with hy | hy
      · exact List.mem_append_left _ hy
      · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl hy))
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)
  have ht : @@TARGETS@@ ∈ (g1 ||| inputsW.getD (↑x1) 0) :: t := by
    have hm := getD_mem (((0 : BitVec @@ROWS@@) :: BitVec.allOnes @@ROWS@@ ::
      (inputsW ++ [g1, g1 ||| inputsW.getD (↑x1) 0])) ++ t) x3
    have h' : (((0 : BitVec @@ROWS@@) :: BitVec.allOnes @@ROWS@@ ::
        (inputsW ++ [g1, g1 ||| inputsW.getD (↑x1) 0])) ++ t).getD x3 0 = @@TARGETS@@ := by
      rw [← h1]; exact h
    rw [h'] at hm
    rcases List.mem_cons.mp hm with hm | hm
    · exact absurd hm (by decide)
    · rcases List.mem_append.mp hm with hm | hm
      · rcases hS _ (List.mem_cons_of_mem _ hm) with hm | hm
        · exact absurd (List.mem_cons.mp hm) (by
            intro hc2
            rcases hc2 with hc2 | hc2
            · exact absurd hc2 (by decide)
            · rcases List.mem_cons.mp hc2 with hc2 | hc2
              · exact absurd hc2 (by decide)
              · exact absurd hc2 (by decide))
        · exact List.mem_cons.mpr (Or.inl hm)
      · exact List.mem_cons_of_mem _ hm
  have hfree : ∀ (j : ℕ) (hj : j < ((g1 ||| inputsW.getD (↑x1) 0) :: t).length),
      ∃ u ∈ baseS ++ ((g1 ||| inputsW.getD (↑x1) 0) :: t).take j,
      ∃ v ∈ baseS ++ ((g1 ||| inputsW.getD (↑x1) 0) :: t).take j,
        ((g1 ||| inputsW.getD (↑x1) 0) :: t)[j] = u &&& v ∨
        ((g1 ||| inputsW.getD (↑x1) 0) :: t)[j] = u ||| v := by
    intro j hj
    cases j with
    | zero =>
      exact ⟨g1, List.mem_append_left _ g1_mem, inputsW.getD (↑x1) 0,
        List.mem_append_left _ (inputs_sub (getD_mem inputsW ↑x1)), Or.inr rfl⟩
    | succ j =>
      have hj' : j < t.length := by
        rw [List.length_cons] at hj
        omega
      obtain ⟨u, hu, v, hv, hop⟩ := h3 j hj'
      exact ⟨u, lift j u hu, v, lift j v hv, hop⟩
  have := free_main hc ((g1 ||| inputsW.getD (↑x1) 0) :: t) hfree ht
  rw [List.length_cons] at this
  omega

theorem shape_sound (hc : NoStartH false @@N@@) :
    @@STATEMENT@@ :=
  shape_gen hc _ _ _ (by decide +kernel) rfl (by decide +kernel)
