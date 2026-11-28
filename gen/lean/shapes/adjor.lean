def adjAv (X2 : List (BitVec @@ROWS@@)) (x4 : Fin 3 → BitVec @@ROWS@@) (L : List (BitVec @@ROWS@@))
    (i : Fin 3) : Bool :=
  L.any fun x9 => x4 i == (X2.getD (↑i) 0 ||| x9)

theorem adjAv_iff (X2 : List (BitVec @@ROWS@@)) (x4 : Fin 3 → BitVec @@ROWS@@) (L : List (BitVec @@ROWS@@))
    (i : Fin 3) : adjAv X2 x4 L i = true ↔ ∃ x9 ∈ L, x4 i = X2.getD (↑i) 0 ||| x9 := by
  unfold adjAv
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x9, h1, h2⟩
    exact ⟨x9, h1, beq_iff_eq.mp h2⟩
  · rintro ⟨x9, h1, h2⟩
    exact ⟨x9, h1, beq_iff_eq.mpr h2⟩

def adjCnt (X2 : List (BitVec @@ROWS@@)) (x4 : Fin 3 → BitVec @@ROWS@@) (L : List (BitVec @@ROWS@@)) : ℕ :=
  (adjAv X2 x4 L 0).toNat + (adjAv X2 x4 L 1).toNat + (adjAv X2 x4 L 2).toNat

theorem adjCnt_le (X2 : List (BitVec @@ROWS@@)) (x4 : Fin 3 → BitVec @@ROWS@@) (L : List (BitVec @@ROWS@@)) :
    adjCnt X2 x4 L ≤ 3 := by
  unfold adjCnt
  have h0 := Bool.toNat_le (adjAv X2 x4 L 0)
  have h1 := Bool.toNat_le (adjAv X2 x4 L 1)
  have h2 := Bool.toNat_le (adjAv X2 x4 L 2)
  omega

theorem adj_add1 {s : List ℕ} (hs : Tr false s) {w u v : BitVec @@ROWS@@} (hu : lay u ∈ base12 ++ s)
    (hv : lay v ∈ base12 ++ s) (hop : w = u &&& v ∨ w = u ||| v) :
    ∃ s' : List ℕ, Tr false s' ∧ s'.length ≤ s.length + 1 ∧ (∀ y ∈ base12 ++ s, y ∈ base12 ++ s') ∧
      lay w ∈ base12 ++ s' := by
  by_cases hin : lay w ∈ base12 ++ s
  · exact ⟨s, hs, by omega, fun y hy => hy, hin⟩
  · have hop' : lay w = lay u &&& lay v ∨ lay w = lay u ||| lay v := by
      rcases hop with e | e
      · left; rw [e, lay_and]
      · right; rw [e, lay_or]
    refine ⟨s ++ [lay w], ?_, by simp, ?_, ?_⟩
    · refine Tr.snoc s _ hs (lay_lt _) ?_ ⟨lay u, hu, lay v, hv, hop'⟩
      intro d hd
      show Nat.beq _ d = false
      rw [beq_false_iff]
      intro he
      exact hin (he ▸ hd)
    · intro y hy
      rw [← List.append_assoc]
      exact List.mem_append_left _ hy
    · rw [← List.append_assoc]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

theorem adj_addif {s : List ℕ} (hs : Tr false s) (old new : Bool) (hon : old = true → new = true)
    (w : BitVec @@ROWS@@) (hold : old = true → lay w ∈ base12 ++ s)
    (hnew : old = false → new = true →
      ∃ u v : BitVec @@ROWS@@, lay u ∈ base12 ++ s ∧ lay v ∈ base12 ++ s ∧ (w = u &&& v ∨ w = u ||| v)) :
    ∃ s' : List ℕ, Tr false s' ∧ s'.length + old.toNat ≤ s.length + new.toNat ∧
      (∀ y ∈ base12 ++ s, y ∈ base12 ++ s') ∧ (new = true → lay w ∈ base12 ++ s') := by
  cases old with
  | true =>
    have hn := hon rfl
    rw [hn]
    exact ⟨s, hs, le_rfl, fun y hy => hy, fun _ => hold rfl⟩
  | false =>
    cases new with
    | true =>
      obtain ⟨u, v, hu, hv, hop⟩ := hnew rfl rfl
      obtain ⟨s', hs', hl, hm, hw⟩ := adj_add1 hs hu hv hop
      exact ⟨s', hs', by simp; omega, hm, fun _ => hw⟩
    | false =>
      exact ⟨s, hs, le_rfl, fun y hy => hy, fun h => Bool.noConfusion h⟩

def adjInv (X1 X2 : List (BitVec @@ROWS@@)) (x4 : Fin 3 → BitVec @@ROWS@@) (L : List (BitVec @@ROWS@@))
    (s : List ℕ) : Prop :=
  (∀ y ∈ X1 ++ L, lay y ∈ base12 ++ s) ∧ (∀ i : Fin 3, adjAv X2 x4 L i = true → lay (x4 i) ∈ base12 ++ s)

theorem adjInv_mono {X1 X2 : List (BitVec @@ROWS@@)} {x4 : Fin 3 → BitVec @@ROWS@@} {L : List (BitVec @@ROWS@@)}
    {s s' : List ℕ} (h : adjInv X1 X2 x4 L s) (hm : ∀ y ∈ base12 ++ s, y ∈ base12 ++ s') :
    adjInv X1 X2 x4 L s' :=
  ⟨fun y hy => hm _ (h.1 y hy), fun i hi => hm _ (h.2 i hi)⟩

theorem adj_ext {X1 X2 : List (BitVec @@ROWS@@)} (hX2 : ∀ i : Fin 3, lay (X2.getD (↑i) 0) ∈ base12)
    (x4 : Fin 3 → BitVec @@ROWS@@) (L : List (BitVec @@ROWS@@)) (w : BitVec @@ROWS@@) {s : List ℕ}
    (hs : Tr false s) (hI : adjInv X1 X2 x4 L s) (hw : lay w ∈ base12 ++ s) :
    ∃ s' : List ℕ, Tr false s' ∧ s'.length + adjCnt X2 x4 L ≤ s.length + adjCnt X2 x4 (L ++ [w]) ∧
      adjInv X1 X2 x4 (L ++ [w]) s' := by
  have hon : ∀ i : Fin 3, adjAv X2 x4 L i = true → adjAv X2 x4 (L ++ [w]) i = true := by
    intro i h
    obtain ⟨x9, h1, h2⟩ := (adjAv_iff X2 x4 L i).mp h
    exact (adjAv_iff X2 x4 _ i).mpr ⟨x9, List.mem_append_left _ h1, h2⟩
  have step : ∀ (i : Fin 3) (t : List ℕ), Tr false t → adjInv X1 X2 x4 L t → lay w ∈ base12 ++ t →
      ∃ t' : List ℕ, Tr false t' ∧ t'.length + (adjAv X2 x4 L i).toNat ≤ t.length + (adjAv X2 x4 (L ++ [w]) i).toNat ∧
        (∀ y ∈ base12 ++ t, y ∈ base12 ++ t') ∧ (adjAv X2 x4 (L ++ [w]) i = true → lay (x4 i) ∈ base12 ++ t') := by
    intro i t ht hIt hwt
    refine adj_addif ht _ _ (hon i) (x4 i) (hIt.2 i) ?_
    intro _ hn
    obtain ⟨x9, h1, h2⟩ := (adjAv_iff X2 x4 _ i).mp hn
    refine ⟨X2.getD (↑i) 0, x9, List.mem_append_left _ (hX2 i), ?_, Or.inr h2⟩
    rcases List.mem_append.mp h1 with h1 | h1
    · exact hIt.1 x9 (List.mem_append_right _ h1)
    · rw [List.mem_singleton.mp h1]; exact hwt
  obtain ⟨s0, hs0, hl0, hm0, hw0⟩ := step 0 s hs hI hw
  have hI0 := adjInv_mono hI hm0
  obtain ⟨s1, hs1, hl1, hm1, hw1⟩ := step 1 s0 hs0 hI0 (hm0 _ hw)
  have hI1 := adjInv_mono hI0 hm1
  obtain ⟨s2, hs2, hl2, hm2, hw2⟩ := step 2 s1 hs1 hI1 (hm1 _ (hm0 _ hw))
  refine ⟨s2, hs2, ?_, ?_, ?_⟩
  · unfold adjCnt
    omega
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hm2 _ (hm1 _ (hm0 _ (hI.1 y (List.mem_append_left _ hy))))
    · rcases List.mem_append.mp hy with hy | hy
      · exact hm2 _ (hm1 _ (hm0 _ (hI.1 y (List.mem_append_right _ hy))))
      · rw [List.mem_singleton.mp hy]; exact hm2 _ (hm1 _ (hm0 _ hw))
  · intro i hi
    match i with
    | 0 => exact hm2 _ (hm1 _ (hw0 hi))
    | 1 => exact hm2 _ (hw1 hi)
    | 2 => exact hw2 hi

theorem adj_key {X1 X2 : List (BitVec @@ROWS@@)} {x3 : BitVec @@ROWS@@}
    (hX1 : ∀ y ∈ X1, lay y ∈ base12) (hX2 : ∀ i : Fin 3, lay (X2.getD (↑i) 0) ∈ base12) (h3 : lay x3 ∈ base12)
    (x4 : Fin 3 → BitVec @@ROWS@@) (x7 : List (BitVec @@ROWS@@))
    (hstep : ∀ (k : ℕ) (hk : k < x7.length), ∃ a b : BitVec @@ROWS@@,
      (a ∈ X1 ++ (x3 :: x7.take k) ∨ ∃ i : Fin 3, a = x4 i ∧ ∃ x9 ∈ x3 :: x7.take k, a = X2.getD (↑i) 0 ||| x9) ∧
      (b ∈ X1 ++ (x3 :: x7.take k) ∨ ∃ i : Fin 3, b = x4 i ∧ ∃ x9 ∈ x3 :: x7.take k, b = X2.getD (↑i) 0 ||| x9) ∧
      (x7[k] = a &&& b ∨ x7[k] = a ||| b)) :
    ∀ k, k ≤ x7.length → ∃ s : List ℕ, Tr false s ∧ s.length ≤ k + adjCnt X2 x4 (x3 :: x7.take k) ∧
      adjInv X1 X2 x4 (x3 :: x7.take k) s := by
  have hR : ∀ (L : List (BitVec @@ROWS@@)) (s : List ℕ) (a : BitVec @@ROWS@@), adjInv X1 X2 x4 L s →
      (a ∈ X1 ++ L ∨ ∃ i : Fin 3, a = x4 i ∧ ∃ x9 ∈ L, a = X2.getD (↑i) 0 ||| x9) → lay a ∈ base12 ++ s := by
    intro L s a hI ha
    rcases ha with ha | ⟨i, e, x9, h1, h2⟩
    · exact hI.1 a ha
    · rw [e]
      exact hI.2 i ((adjAv_iff X2 x4 L i).mpr ⟨x9, h1, e ▸ h2⟩)
  intro k
  induction k with
  | zero =>
    intro _
    have hI : adjInv X1 X2 x4 [] [] := by
      refine ⟨?_, ?_⟩
      · intro y hy
        rw [List.append_nil] at hy
        exact List.mem_append_left _ (hX1 y hy)
      · intro i hi
        rw [adjAv_iff] at hi
        obtain ⟨x9, h1, _⟩ := hi
        simp at h1
    obtain ⟨s, hs, hl, hI'⟩ := adj_ext hX2 x4 [] x3 Tr.nil hI (List.mem_append_left _ h3)
    have e0 : adjCnt X2 x4 [] = 0 := rfl
    refine ⟨s, hs, ?_, ?_⟩
    · rw [List.take_zero]
      simp only [List.length_nil] at hl
      have e1 : ([] : List (BitVec @@ROWS@@)) ++ [x3] = [x3] := rfl
      rw [e1] at hl
      omega
    · rw [List.take_zero]
      exact hI'
  | succ k ih =>
    intro hk
    obtain ⟨s, hs, hl, hI⟩ := ih (by omega)
    have hk' : k < x7.length := by omega
    obtain ⟨a, b, ha, hb, hop⟩ := hstep k hk'
    obtain ⟨s1, hs1, hl1, hm1, hw1⟩ := adj_add1 hs (hR _ s a hI ha) (hR _ s b hI hb) hop
    obtain ⟨s2, hs2, hl2, hI2⟩ := adj_ext hX2 x4 (x3 :: x7.take k) x7[k] hs1 (adjInv_mono hI hm1) hw1
    have e : x3 :: x7.take (k + 1) = (x3 :: x7.take k) ++ [x7[k]] := by
      rw [List.take_succ_eq_append_getElem hk']
      rfl
    rw [e]
    refine ⟨s2, hs2, ?_, hI2⟩
    omega

theorem shape_gen (hc : NoStartH false @@N@@) (X1 X2 : List (BitVec @@ROWS@@)) (x3 TG : BitVec @@ROWS@@)
    (P : (Fin 3 → BitVec @@ROWS@@) → Prop) (Q : (Fin 3 → BitVec @@ROWS@@) → List (BitVec @@ROWS@@) → Prop)
    (hX1 : (X1.all fun y => decide (lay y ∈ base12)) = true)
    (hX2 : ((List.finRange 3).all fun i => decide (lay (X2.getD (↑i) 0) ∈ base12)) = true)
    (h3 : decide (lay x3 ∈ base12) = true) (hT : TG = @@TARGETS@@) :
    ∀ (x4 : Fin (3 : ℕ) → BitVec (@@ROWS@@ : ℕ)), P x4 →
      have x6 : List (BitVec (@@ROWS@@ : ℕ)) → BitVec (@@ROWS@@ : ℕ) → Prop :=
        fun (x6 : List (BitVec (@@ROWS@@ : ℕ))) (x7 : BitVec (@@ROWS@@ : ℕ)) =>
          x7 ∈ X1 ++ x6 ∨ ∃ (x8 : Fin (3 : ℕ)), x7 = x4 x8 ∧ ∃ x9 ∈ x6, x7 = X2.getD ↑x8 (0 : BitVec (@@ROWS@@ : ℕ)) ||| x9;
      ∀ (x7 : List (BitVec (@@ROWS@@ : ℕ))), x7.length ≤ (@@LEN@@ : ℕ) → Q x4 x7 →
        (∀ (x10 : ℕ) (x11 : x10 < x7.length), ∃ (x12 : BitVec (@@ROWS@@ : ℕ)) (x13 : BitVec (@@ROWS@@ : ℕ)),
          x6 (x3 :: List.take x10 x7) x12 ∧ x6 (x3 :: List.take x10 x7) x13 ∧
            (x7[x10] = x12 &&& x13 ∨ x7[x10] = x12 ||| x13)) →
        ¬x6 (x3 :: x7) TG := by
  subst hT
  intro x4 _
  dsimp only
  intro x7 hlen _ hstep hT
  have hX1' : ∀ y ∈ X1, lay y ∈ base12 := fun y hy => of_decide_eq_true (List.all_eq_true.mp hX1 y hy)
  have hX2' : ∀ i : Fin 3, lay (X2.getD (↑i) 0) ∈ base12 :=
    fun i => of_decide_eq_true (List.all_eq_true.mp hX2 i (List.mem_finRange i))
  have h3' : lay x3 ∈ base12 := of_decide_eq_true h3
  obtain ⟨s, hs, hl, hI⟩ := adj_key hX1' hX2' h3' x4 x7 hstep x7.length le_rfl
  rw [List.take_length] at hl hI
  have hc3 := adjCnt_le X2 x4 (x3 :: x7)
  have hmem : lay @@TARGETS@@ ∈ base12 ++ s := by
    rcases hT with h | ⟨i, e, x9, h1, h2⟩
    · exact hI.1 _ h
    · rw [e]
      exact hI.2 i ((adjAv_iff X2 x4 _ i).mpr ⟨x9, h1, e ▸ h2⟩)
  rw [lay_target] at hmem
  rcases List.mem_append.mp hmem with h2 | h2
  · exact absurd h2 (by decide)
  · exact no_trace hc hs (by omega) h2

theorem shape_sound (hc : NoStartH false @@N@@) :
    @@STATEMENT@@ :=
  shape_gen hc _ _ _ _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
