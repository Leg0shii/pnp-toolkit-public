theorem shape_gen (hc : NoStartH false @@N@@) (X : List (BitVec @@ROWS@@)) (TG : BitVec @@ROWS@@)
    (hX : X = baseW) (hT : TG = @@TARGETS@@) :
    ∀ (x3 : List (BitVec @@ROWS@@)), TG ∈ X ++ x3 →
      (∀ (x5 : Fin x3.length), x3.get x5 ∉ X ++ List.take (↑x5) x3 ∧ x3.get x5 ≠ 0 ∧ x3.get x5 ≠ -1 ∧
        ∃ x7 ∈ X ++ List.take (↑x5) x3, ∃ x8 ∈ X ++ List.take (↑x5) x3,
          x3.get x5 = x7 &&& x8 ∨ x3.get x5 = x7 ||| x8) →
      @@N1@@ ≤ x3.length := by
  subst hX hT
  intro x3 hmem hstep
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
    obtain ⟨_, _, _, x7, h7, x8, h8, hop⟩ := hstep ⟨j, hj⟩
    exact ⟨x7, hsub j x7 h7, x8, hsub j x8 h8, hop⟩
  have := free_main hc x3 hfree ht
  omega

theorem shape_sound (hc : NoStartH false @@N@@) :
    @@STATEMENT@@ :=
  shape_gen hc _ _ (by decide +kernel) (by decide +kernel)
