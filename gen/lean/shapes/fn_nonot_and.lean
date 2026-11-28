theorem shape_gen (hc : NoStartH false @@N@@) (F : (Fin @@NIN@@ → Bool) → Bool) (Q1 Q2 Q3 : ℕ → ℕ → Prop)
    (hF : ofBools ((eRows ++ nRows).map fun a => F fun (i : Fin @@NIN@@) => a.testBit ↑i) = @@GTG@@) :
    ∀ (x1 : List PEqualNP.CircuitLowerBounds.Gate) (x2 x3 : ℕ), x1.length = @@NM1@@ →
      PEqualNP.MetaComplexity.FanInTwo
        ({ gates := x1, output := 0 } : PEqualNP.CircuitLowerBounds.Circuit) →
      List.countP (fun (x6 : PEqualNP.CircuitLowerBounds.Gate) => x6.op.eval [Bool.false]) x1 = 0 →
      Q1 x2 x3 → Q2 x2 x3 → Q3 x2 x3 →
      ∃ (x10 : Fin @@NIN@@ → Bool),
        ((({ gates := x1, output := 0 } : PEqualNP.CircuitLowerBounds.Circuit).wires
            (@@INPX10@@)).getD x2 Bool.false &&
          (({ gates := x1, output := 0 } : PEqualNP.CircuitLowerBounds.Circuit).wires
            (@@INPX10@@)).getD x3 Bool.false) ≠ F x10 := by
  intro G o1 o2 hlen hfan hcnt _ _ _
  by_contra hne
  have hall : ∀ x10 : Fin @@NIN@@ → Bool,
      ((G.foldl stepW (inpF x10)).getD o1 false && (G.foldl stepW (inpF x10)).getD o2 false) = F x10 := by
    intro x10
    by_contra h
    exact hne ⟨x10, h⟩
  have hm : ∀ g ∈ G ++ [({ op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [o1, o2] } :
      PEqualNP.CircuitLowerBounds.Gate)], (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨hop, hl⟩ := hfan g hg
      have hn : ¬ (g.op.eval [false] = true) := List.countP_eq_zero.mp hcnt g hg
      have h3 : g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
          g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨
          g.op = PEqualNP.CircuitLowerBounds.GateOp.not := by
        simpa using hop
      refine ⟨?_, hl⟩
      rcases h3 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        apply hn
        rw [h]
        rfl
    · rw [List.mem_singleton.mp hg]
      exact ⟨Or.inl rfl, le_refl _⟩
  apply circ_any hc _ (by rw [List.length_append, hlen]; rfl) hm (@@B@@ + @@NM1@@)
  rw [← hF]
  unfold colOf rowsL
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  show (List.foldl stepW (inpF fun (i : Fin @@NIN@@) => a.testBit ↑i) (G ++ [_])).getD (@@B@@ + @@NM1@@) false =
    F fun (i : Fin @@NIN@@) => a.testBit ↑i
  rw [← hall, List.foldl_append]
  obtain ⟨t, h1, h2⟩ := fold_app G (inpF fun (i : Fin @@NIN@@) => a.testBit ↑i)
  have hX : (inpF fun (i : Fin @@NIN@@) => a.testBit ↑i).length = @@B@@ :=
    rowsL_m (List.mem_map.mpr ⟨a, ‹a ∈ eRows ++ nRows›, rfl⟩)
  have hW : (G.foldl stepW (inpF fun (i : Fin @@NIN@@) => a.testBit ↑i)).length = @@B@@ + @@NM1@@ := by
    rw [h1, List.length_append, hX, h2, hlen]
  have e : ∀ (W : List Bool), W.length = @@B@@ + @@NM1@@ →
      (stepW W ({ op := PEqualNP.CircuitLowerBounds.GateOp.and, inputs := [o1, o2] } :
        PEqualNP.CircuitLowerBounds.Gate)).getD (@@B@@ + @@NM1@@) false =
      (W.getD o1 false && W.getD o2 false) := by
    intro W hWl
    show (W ++ [_]).getD (@@B@@ + @@NM1@@) false = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hWl])]
    simp [hWl, PEqualNP.CircuitLowerBounds.GateOp.eval]
  exact e _ hW

theorem shape_sound (hc : NoStartH false @@N@@) :
    @@STATEMENT@@ :=
  shape_gen hc _ _ _ _ (by decide +kernel)
