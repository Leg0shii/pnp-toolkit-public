theorem shape_gen (hc : NoStartH false @@N@@) (X : List (BitVec @@ROWS@@)) (TG : BitVec @@ROWS@@)
    (Q1 Q2 Q3 Q4 : List (BitVec @@ROWS@@ × BitVec @@ROWS@@ × BitVec @@ROWS@@) → Prop)
    (hX : (X.all fun y => decide (y ∈ baseS)) = true) (hT : TG = @@TARGETS@@) :
    ∀ (x2 : List (BitVec @@ROWS@@ × BitVec @@ROWS@@ × BitVec @@ROWS@@)), x2.length = @@N@@ →
      Q1 x2 → Q2 x2 → Q3 x2 → Q4 x2 →
      (∀ (x8 : Fin x2.length),
        (x2.get x8).2.1 ∈ X ++ List.map Prod.fst (List.take (↑x8) x2) ∧
        (x2.get x8).2.2 ∈ X ++ List.map Prod.fst (List.take (↑x8) x2) ∧
        ((x2.get x8).1 = (x2.get x8).2.1 &&& (x2.get x8).2.2 ∨
         (x2.get x8).1 = (x2.get x8).2.1 ||| (x2.get x8).2.2)) →
      (List.map Prod.fst x2).getLast? ≠ Option.some TG := by
  subst hT
  intro x2 hlen _ _ _ _ hstep hlast
  have hXs : ∀ y ∈ X, y ∈ baseS := fun y hy => of_decide_eq_true (List.all_eq_true.mp hX y hy)
  have hsub : ∀ (j : ℕ) (y : BitVec @@ROWS@@), y ∈ X ++ List.map Prod.fst (List.take j x2) →
      y ∈ baseS ++ (List.map Prod.fst x2).take j := by
    intro j y hy
    rw [← List.map_take]
    rcases List.mem_append.mp hy with hy | hy
    · exact List.mem_append_left _ (hXs y hy)
    · exact List.mem_append_right _ hy
  have hfree : ∀ (j : ℕ) (hj : j < (List.map Prod.fst x2).length),
      ∃ u ∈ baseS ++ (List.map Prod.fst x2).take j, ∃ v ∈ baseS ++ (List.map Prod.fst x2).take j,
        (List.map Prod.fst x2)[j] = u &&& v ∨ (List.map Prod.fst x2)[j] = u ||| v := by
    intro j hj
    have hj' : j < x2.length := by
      rw [List.length_map] at hj
      exact hj
    obtain ⟨h1, h2, hop⟩ := hstep ⟨j, hj'⟩
    have e : (List.map Prod.fst x2)[j] = (x2.get ⟨j, hj'⟩).1 := by
      rw [List.getElem_map]
      rfl
    rw [e]
    exact ⟨_, hsub j _ h1, _, hsub j _ h2, hop⟩
  have ht : @@TARGETS@@ ∈ List.map Prod.fst x2 := List.mem_of_getLast? hlast
  have := free_main hc (List.map Prod.fst x2) hfree ht
  rw [List.length_map] at this
  omega

theorem shape_sound (hc : NoStartH false @@N@@) :
    @@STATEMENT@@ :=
  shape_gen hc _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)
