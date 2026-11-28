theorem shape_gen (hc : NoStartH false @@N@@) (E Y : List (BitVec @@ROWS@@)) (TG : BitVec @@ROWS@@)
    (hY : ∀ x1 ∈ E, Y ++ [x1] = baseW) (hT : TG = @@TARGETS@@) :
    ∀ x1 ∈ E, ∀ (x3 : List (BitVec @@ROWS@@)), TG ∈ (Y ++ [x1]) ++ x3 →
      (∀ (x6 : Fin x3.length), ∃ x8 ∈ (Y ++ [x1]) ++ List.take (↑x6) x3,
        ∃ x9 ∈ (Y ++ [x1]) ++ List.take (↑x6) x3, x3.get x6 = x8 &&& x9 ∨ x3.get x6 = x8 ||| x9) →
      @@N1@@ ≤ x3.length := by
  subst hT
  intro x1 hx1 x3 hmem hstep
  rw [hY x1 hx1] at hmem hstep
  have hsub : ∀ (j : ℕ) (y : BitVec @@ROWS@@), y ∈ baseW ++ x3.take j → y ∈ baseS ++ x3.take j := by
    intro j y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact List.mem_append_left _ (baseW_sub hy)
    · exact List.mem_append_right _ hy
  have ht : @@TARGETS@@ ∈ x3 := by
    rcases List.mem_append.mp hmem with h | h
    · exact absurd h (by decide)
    · exact h
  have hfree : ∀ (j : ℕ) (hj : j < x3.length), ∃ u ∈ baseS ++ x3.take j, ∃ v ∈ baseS ++ x3.take j,
      x3[j] = u &&& v ∨ x3[j] = u ||| v := by
    intro j hj
    obtain ⟨x8, h8, x9, h9, hop⟩ := hstep ⟨j, hj⟩
    exact ⟨x8, hsub j x8 h8, x9, hsub j x9 h9, hop⟩
  have := free_main hc x3 hfree ht
  omega

theorem shape_sound (hc : NoStartH false @@N@@) :
    @@STATEMENT@@ :=
  shape_gen hc _ _ _ (by
    intro x1 hx1
    rw [List.mem_singleton] at hx1
    subst hx1
    decide +kernel) (by decide +kernel)
