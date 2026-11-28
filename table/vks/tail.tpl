set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma checked : checkW compactFormula keys 12 words = true := by decide +kernel

lemma unsat : ¬ FormulaSat compactFormula := checkW_sound _ _ _ _ checked

lemma lower (t : ℕ) (h : HasLitSize 4 goalFn t) : 6 ≤ t := by
  by_contra ht
  obtain ⟨C, hC, hs, he⟩ := h
  exact unsat (compact_sat (sat_of_lit ⟨C, hC, by omega, he⟩))

end PEqualNP.Outside.V_meta_9718__k6

open PEqualNP.Outside.V_meta_9718__k6 in
theorem PEqualNP.Outside.V_meta_9718__k6 :
PEqualNP.Represents.HasLitSize 4 (fun x : Fin 4 → Bool => (965 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 ∧
  ∀ t : ℕ, PEqualNP.Represents.HasLitSize 4 (fun x : Fin 4 → Bool => (965 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 6 ≤ t :=
  ⟨upper, lower⟩
