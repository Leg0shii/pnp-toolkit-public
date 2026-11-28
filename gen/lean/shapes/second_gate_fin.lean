def gate2 : List (BitVec @@ROWS@@) := @@GATE2@@

theorem gate2_all : (gate2.all fun x => baseS.any fun u => baseS.any fun v =>
    (x == u &&& v) || (x == u ||| v)) = true := by decide +kernel

theorem gate2_step {x : BitVec @@ROWS@@} (hx : x ∈ gate2) :
    ∃ u ∈ baseS, ∃ v ∈ baseS, x = u &&& v ∨ x = u ||| v := by
  have h := List.all_eq_true.mp gate2_all x hx
  obtain ⟨u, hu, h⟩ := List.any_eq_true.mp h
  obtain ⟨v, hv, h⟩ := List.any_eq_true.mp h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨u, hu, v, hv, h⟩

theorem shape_gen (hc : NoStartH false @@N@@) (E Y : List (BitVec @@ROWS@@)) (TG : BitVec @@ROWS@@)
    (hE : E = gate2) (hY : Y = baseW) (hT : TG = @@TARGETS@@) :
    ∀ x1 ∈ E, ∀ (x3 : List (BitVec @@ROWS@@)), TG ∈ (Y ++ [x1]) ++ x3 →
      (∀ (x6 : Fin x3.length), ∃ x8 ∈ (Y ++ [x1]) ++ List.take (↑x6) x3,
        ∃ x9 ∈ (Y ++ [x1]) ++ List.take (↑x6) x3, x3.get x6 = x8 &&& x9 ∨ x3.get x6 = x8 ||| x9) →
      @@N@@ ≤ x3.length := by
  subst hE hY hT
  intro x1 hx1 x3 hmem hstep
  have hsub : ∀ (j : ℕ) (y : BitVec @@ROWS@@), y ∈ (baseW ++ [x1]) ++ x3.take j →
      y ∈ baseS ++ (x1 :: x3).take (j + 1) := by
    intro j y hy
    rw [List.take_succ_cons]
    rcases List.mem_append.mp hy with hy | hy
    · rcases List.mem_append.mp hy with hy | hy
      · exact List.mem_append_left _ (baseW_sub hy)
      · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hy)))
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hy)
  have ht : @@TARGETS@@ ∈ x1 :: x3 := by
    rcases List.mem_append.mp hmem with h | h
    · rcases List.mem_append.mp h with h | h
      · exact absurd h (by decide)
      · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h))
    · exact List.mem_cons_of_mem _ h
  have hfree : ∀ (j : ℕ) (hj : j < (x1 :: x3).length),
      ∃ u ∈ baseS ++ (x1 :: x3).take j, ∃ v ∈ baseS ++ (x1 :: x3).take j,
        (x1 :: x3)[j] = u &&& v ∨ (x1 :: x3)[j] = u ||| v := by
    intro j hj
    cases j with
    | zero =>
      obtain ⟨u, hu, v, hv, h⟩ := gate2_step hx1
      exact ⟨u, List.mem_append_left _ hu, v, List.mem_append_left _ hv, h⟩
    | succ j =>
      have hj' : j < x3.length := by
        rw [List.length_cons] at hj
        omega
      obtain ⟨x8, h8, x9, h9, hop⟩ := hstep ⟨j, hj'⟩
      exact ⟨x8, hsub j x8 h8, x9, hsub j x9 h9, hop⟩
  have := free_main hc (x1 :: x3) hfree ht
  rw [List.length_cons] at this
  omega

theorem shape_sound (hc : NoStartH false @@N@@) :
    @@STATEMENT@@ :=
  shape_gen hc _ _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
