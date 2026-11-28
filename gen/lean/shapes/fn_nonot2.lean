theorem shape_gen (hc : NoStartH false @@N@@) (F0 F1 : (Fin @@NIN@@ → Bool) → Bool)
    (Q1 Q2 : PEqualNP.CircuitLowerBounds.Circuit → Prop)
    (hF : ofBools ((eRows ++ nRows).map fun a =>
      bif a.testBit @@NIN@@ then F1 fun (i : Fin @@NIN@@) => a.testBit ↑i
      else F0 fun (i : Fin @@NIN@@) => a.testBit ↑i) = @@GTG@@) :
    ∀ (x4 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.FanInTwo x4 →
      x4.size = @@N@@ →
      List.countP (fun (x7 : PEqualNP.CircuitLowerBounds.Gate) => x7.op.eval [Bool.false]) x4.gates = 0 →
      Q1 x4 → Q2 x4 →
      (∀ (x10 : Fin @@NIN@@ → Bool), x4.eval (@@INPF@@) = F0 x10) →
      ∃ (x11 : Fin @@NIN@@ → Bool), x4.eval (@@INPT@@) ≠ F1 x11 := by
  intro C hfan hsize hcnt _ _ h0
  by_contra hne
  have h1 : ∀ x11 : Fin @@NIN@@ → Bool, C.eval (inpF true x11) = F1 x11 := by
    intro x11
    by_contra h
    exact hne ⟨x11, h⟩
  have hm : ∀ g ∈ C.gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    obtain ⟨hop, hl⟩ := hfan g hg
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
  apply circ_any hc C.gates (le_of_eq hsize) hm C.output
  rw [← hF]
  unfold colOf rowsL
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  show C.eval (inpF (a.testBit @@NIN@@) fun (i : Fin @@NIN@@) => a.testBit ↑i) =
    bif a.testBit @@NIN@@ then F1 fun (i : Fin @@NIN@@) => a.testBit ↑i
    else F0 fun (i : Fin @@NIN@@) => a.testBit ↑i
  cases a.testBit @@NIN@@
  · exact h0 fun (i : Fin @@NIN@@) => a.testBit ↑i
  · exact h1 fun (i : Fin @@NIN@@) => a.testBit ↑i

theorem shape_sound (hc : NoStartH false @@N@@) :
    @@STATEMENT@@ :=
  shape_gen hc _ _ _ _ (by decide +kernel)
