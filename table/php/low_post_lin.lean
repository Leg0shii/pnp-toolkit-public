def satb (a : W → Bool) (C : LinClause W) : Bool :=
  decide (∃ q ∈ C, (Odd (q.1.filter (fun v => a v = true)).card ↔ q.2 = true))
theorem satb_sat {a : W → Bool} {C : LinClause W} (h : satb a C = true) : LinClauseSat a C := by
  unfold satb at h
  rw [decide_eq_true_eq] at h
  exact h

theorem factP : ∀ i : Fin @@M@@, ∀ k, k ≠ kP i → ∀ m ∈ pts k,
    satb (asg m) (linOfClause (Finset.univ.image (fun j : Fin @@N@@ => ((i, j), true)))) = true := by decide +kernel
theorem factH : ∀ (i i' : Fin @@M@@) (j : Fin @@N@@), i ≠ i' → ∀ k, k ≠ kH i i' j → ∀ m ∈ pts k,
    satb (asg m) (linOfClause {((i, j), false), ((i', j), false)}) = true := by decide +kernel
theorem factV : ∀ v : W, ∃ i : Fin @@NF@@, ∃ m ∈ pts i, ∃ m' ∈ pts i, asg m v = true ∧ asg m' v = false := by decide +kernel
theorem factE : ∀ k : Fin @@NF@@, pts k ≠ [] := by decide +kernel

def FF : Set (LinClause W) := (fun C => linOfClause C) '' PHP @@M@@ @@N@@

theorem HH : ∀ R ∈ FF, ∃ k0 : Fin @@NF@@, ∀ k, k ≠ k0 → ∀ a, Pt k a → LinClauseSat a R := by
  rintro R ⟨C, hC, rfl⟩
  rcases hC with ⟨i, rfl⟩ | ⟨i, i', j, hne, rfl⟩
  · exact ⟨kP i, fun k hk a ⟨m, hm, e⟩ => e ▸ satb_sat (factP i k hk m hm)⟩
  · exact ⟨kH i i' j, fun k hk a ⟨m, hm, e⟩ => e ▸ satb_sat (factH i i' j hne k hk m hm)⟩

theorem hF1 : ∀ R ∈ FF, ∀ q ∈ R, q.1.card = 1 := by
  rintro R ⟨C, hC, rfl⟩ q hq
  simp only [linOfClause, Finset.mem_image] at hq
  obtain ⟨l, _, rfl⟩ := hq
  simp

theorem exP (k : Fin @@NF@@) : ∃ a, Pt k a := by
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ (factE k)
  exact ⟨_, m, hm, rfl⟩

theorem hVV (v : W) : ∃ i, ∃ p p' : W → Bool, Pt i p ∧ Pt i p' ∧ p v = true ∧ p' v = false := by
  obtain ⟨i, m, h1, m', h2, h3, h4⟩ := factV v
  exact ⟨i, asg m, asg m', ⟨m, h1, rfl⟩, ⟨m', h2, rfl⟩, h3, h4⟩

end PEqualNP.Outside.@@MOD@@

theorem PEqualNP.Outside.@@MOD@@ : ¬ (∃ π : List (PEqualNP.ProofComplexity.LinClause (Fin @@M@@ × Fin @@N@@)), PEqualNP.ProofComplexity.IsLinRefutation (PEqualNP.ProofComplexity.PHP @@M@@ @@N@@) π ∧ π.length ≤ @@K@@) := by
  rintro ⟨π, ⟨h1, h2⟩, h3⟩
  have := PEqualNP.Outside.@@MOD@@.low PEqualNP.Outside.@@MOD@@.FF PEqualNP.Outside.@@MOD@@.Pt PEqualNP.Outside.@@MOD@@.HH PEqualNP.Outside.@@MOD@@.hF1 PEqualNP.Outside.@@MOD@@.exP PEqualNP.Outside.@@MOD@@.hVV h1 h2
  rw [Fintype.card_fin] at this
  omega
