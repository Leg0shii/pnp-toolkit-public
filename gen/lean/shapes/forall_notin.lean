theorem shape_gen (hc : NoStartH false @@N@@) (X : List (BitVec @@ROWS@@)) (TG : BitVec @@ROWS@@)
    (hX : X = baseS) (hT : TG = @@TARGETS@@) :
    ∀ (x2 : List (BitVec @@ROWS@@)), x2.length ≤ @@N@@ →
      (∀ (x4 : ℕ) (x5 : x4 < x2.length), x2[x4] ∉ X ++ List.take x4 x2 ∧
        ∃ x6 ∈ X ++ List.take x4 x2, ∃ x7 ∈ X ++ List.take x4 x2,
          x2[x4] = x6 &&& x7 ∨ x2[x4] = x6 ||| x7) →
      TG ∉ X ++ x2 := by
  subst hX hT
  intro x2 hlen hstep hmem
  have ht : @@TARGETS@@ ∈ x2 := by
    rcases List.mem_append.mp hmem with h | h
    · exact absurd h (by decide)
    · exact h
  have := free_main hc x2 (fun j hj => (hstep j hj).2) ht
  omega

theorem shape_sound (hc : NoStartH false @@N@@) :
    @@STATEMENT@@ :=
  shape_gen hc _ _ (by decide +kernel) (by decide +kernel)
