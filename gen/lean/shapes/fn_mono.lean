theorem shape_gen (hc : NoStartH false @@N@@) (F : (Fin @@NIN@@ → Bool) → Bool)
    (Q1 : PEqualNP.CircuitLowerBounds.Circuit → Prop)
    (hF : ofBools ((eRows ++ nRows).map fun a => F fun (i : Fin @@NIN@@) => a.testBit ↑i) = @@GTG@@) :
    ∀ (x2 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x2 →
      x2.size = @@N@@ → Q1 x2 →
      ∃ (x6 : Fin @@NIN@@ → Bool), x2.eval (@@INPX6@@) ≠ F x6 := by
  intro C hmono hsize _
  by_contra hne
  have hall : ∀ x6 : Fin @@NIN@@ → Bool, C.eval (inpF x6) = F x6 := by
    intro x6
    by_contra h
    exact hne ⟨x6, h⟩
  have hm : ∀ g ∈ C.gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    have := hmono g hg
    simpa using this
  apply circ_any hc C.gates (le_of_eq hsize) hm C.output
  rw [← hF]
  unfold colOf rowsL
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  exact hall fun (i : Fin @@NIN@@) => a.testBit ↑i

theorem shape_sound (hc : NoStartH false @@N@@) :
    @@STATEMENT@@ :=
  shape_gen hc _ _ (by decide +kernel)
