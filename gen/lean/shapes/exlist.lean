theorem shape_sound (hc : NoStartH false @@N@@) :
    @@STATEMENT@@ := by
  rintro ⟨x1, hlen, htake, hlast, hnd, hstep⟩
  have hg : ∀ i, i < @@LEN@@ → ∃ h : i < x1.length, x1.getD i 0 = x1[i] := by
    intro i hi
    have h : i < x1.length := by omega
    exact ⟨h, by simp [List.getD_eq_getElem?_getD, h]⟩
  have hdl : (x1.drop @@B@@).length = @@N@@ := by
    rw [List.length_drop]; omega
  have hsub : ∀ y ∈ x1.take @@B@@, y ∈ baseS := by
    intro y hy
    rw [htake] at hy
    exact baseW_sub hy
  have hd : ∀ (j : ℕ) (hj : j < (x1.drop @@B@@).length),
      (x1.drop @@B@@)[j] = x1.getD (@@B@@ + j) 0 := by
    intro j hj
    obtain ⟨h1, e⟩ := hg (@@B@@ + j) (by omega)
    rw [e, List.getElem_drop]
  have hfree : ∀ (j : ℕ) (hj : j < (x1.drop @@B@@).length),
      ∃ u ∈ baseS ++ (x1.drop @@B@@).take j, ∃ v ∈ baseS ++ (x1.drop @@B@@).take j,
        (x1.drop @@B@@)[j] = u &&& v ∨ (x1.drop @@B@@)[j] = u ||| v := by
    intro j hj
    have e9 : @@B1@@ + (j + 1) = @@B@@ + j := by omega
    have hmem : ∀ y ∈ x1.take (@@B@@ + j), y ∈ baseS ++ (x1.drop @@B@@).take j := by
      intro y hy
      rw [List.take_add] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact List.mem_append_left _ (hsub y hy)
      · exact List.mem_append_right _ hy
    have hs : x1.getD (@@B@@ + j) 0 = @@ONES@@ ∨ ∃ x6 x7 : BitVec @@ROWS@@,
        x6 ∈ x1.take (@@B@@ + j) ∧ x7 ∈ x1.take (@@B@@ + j) ∧
        (x1.getD (@@B@@ + j) 0 = x6 &&& x7 ∨ x1.getD (@@B@@ + j) 0 = x6 ||| x7) := by
      have h := hstep (j + 1) (by omega) (by omega)
      rw [e9] at h
      exact h
    rw [hd j hj]
    rcases hs with h1 | ⟨x6, x7, h6, h7, hop⟩
    · refine ⟨@@ONES@@, List.mem_append_left _ ones_mem, @@ONES@@,
        List.mem_append_left _ ones_mem, Or.inl ?_⟩
      rw [h1]; decide
    · exact ⟨x6, hmem x6 h6, x7, hmem x7 h7, hop⟩
  have ht : @@TARGETS@@ ∈ x1.drop @@B@@ := by
    have hj : @@NM1@@ < (x1.drop @@B@@).length := by omega
    have e := hd @@NM1@@ hj
    have e2 : x1.getD (@@B@@ + @@NM1@@) 0 = @@TARGETS@@ := hlast
    rw [e2] at e
    rw [← e]
    exact List.getElem_mem hj
  have := free_main hc (x1.drop @@B@@) hfree ht
  omega
