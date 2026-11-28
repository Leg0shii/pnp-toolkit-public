@@INPDEFS@@

def eRows : List ℕ := @@EROWS@@

def nRows : List ℕ := @@NROWS@@

def rowsL : List (List Bool) := (eRows ++ nRows).map inpOf

theorem rowsL_len : rowsL.length = @@ROWS@@ := by decide

theorem rowsL_all : (rowsL.all fun X => decide (X.length = @@B@@)) = true := by decide +kernel

theorem rowsL_m {X : List Bool} (h : X ∈ rowsL) : X.length = @@B@@ :=
  of_decide_eq_true (List.all_eq_true.mp rowsL_all X h)

def col0 (i : ℕ) : ℕ := ofBools (rowsL.map fun X => X.getD i false)

theorem col0_all : ((List.range @@B@@).all fun i => decide (col0 i ∈ base12)) = true := by
  decide +kernel

theorem col0_mem (i : ℕ) (h : i < @@B@@) : col0 i ∈ base12 :=
  of_decide_eq_true (List.all_eq_true.mp col0_all i (List.mem_range.mpr h))

def colOf (G : List PEqualNP.CircuitLowerBounds.Gate) (k : ℕ) : ℕ :=
  ofBools (rowsL.map fun X => (G.foldl stepW X).getD k false)

theorem colOf_lt (G : List PEqualNP.CircuitLowerBounds.Gate) (i : ℕ) (h : i < @@B@@) :
    colOf G i = col0 i := by
  unfold colOf col0
  congr 1
  apply List.map_congr_left
  intro X hX
  obtain ⟨t, h1, _⟩ := fold_app G X
  rw [h1, getD_app_lt _ _ _ (by rw [rowsL_m hX]; exact h)]

theorem colOf_ge (G : List PEqualNP.CircuitLowerBounds.Gate) (k : ℕ) (h : @@B@@ + G.length ≤ k) :
    colOf G k = 0 := by
  unfold colOf
  rw [← ofBools_false rowsL]
  congr 1
  apply List.map_congr_left
  intro X hX
  obtain ⟨t, h1, h2⟩ := fold_app G X
  rw [h1]
  exact getD_ge _ _ (by rw [List.length_append, rowsL_m hX, h2]; exact h)

@@GATECOL@@
theorem circ_any (hc : NoStartH false @@N@@) (G : List PEqualNP.CircuitLowerBounds.Gate)
    (hlen : G.length ≤ @@N@@)
    (hmono : ∀ g ∈ G, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) (out : ℕ) :
    colOf G out ≠ @@GTG@@ := by
  intro htgt
  have hfree : ∀ (j : ℕ) (hj : j < ((List.range G.length).map fun j => colOf G (@@B@@ + j)).length),
      ∃ u ∈ base12 ++ ((List.range G.length).map fun j => colOf G (@@B@@ + j)).take j,
      ∃ v ∈ base12 ++ ((List.range G.length).map fun j => colOf G (@@B@@ + j)).take j,
        ((List.range G.length).map fun j => colOf G (@@B@@ + j))[j] = u &&& v ∨
        ((List.range G.length).map fun j => colOf G (@@B@@ + j))[j] = u ||| v := by
    intro j hj
    have hjG : j < G.length := by
      rw [List.length_map, List.length_range] at hj
      exact hj
    have e0 : ((List.range G.length).map fun j => colOf G (@@B@@ + j))[j]'hj = colOf G (@@B@@ + j) := by
      rw [List.getElem_map, List.getElem_range]
    have e1 : colOf G (@@B@@ + j) = ofBools (rowsL.map fun X => G[j].op.eval (G[j].inputs.map fun i =>
        decide (i < @@B@@ + j) && (G.foldl stepW X).getD i false)) := by
      unfold colOf
      congr 1
      apply List.map_congr_left
      intro X hX
      have := wires_spec G X j hjG
      rw [rowsL_m hX] at this
      exact this
    obtain ⟨hop, hl2⟩ := hmono G[j] (List.getElem_mem hjG)
    obtain ⟨u, v, hu, hv, huv⟩ := gate_col rowsL rowsL_len G[j] hop hl2
      (fun i X => decide (i < @@B@@ + j) && (G.foldl stepW X).getD i false)
    have hin : ∀ w : ℕ, (w = 0 ∨ w = @@GONES@@ ∨ ∃ i, w = ofBools (rowsL.map
        (fun X => decide (i < @@B@@ + j) && (G.foldl stepW X).getD i false))) →
        w ∈ base12 ++ ((List.range G.length).map fun j => colOf G (@@B@@ + j)).take j := by
      intro w hw
      rcases hw with hw | hw | ⟨i, hw⟩
      · rw [hw]; exact List.mem_append_left _ (by decide)
      · rw [hw]; exact List.mem_append_left _ (by decide)
      · by_cases hi : i < @@B@@ + j
        · have e2 : w = colOf G i := by
            rw [hw]
            unfold colOf
            congr 1
            apply List.map_congr_left
            intro X _
            simp [hi]
          by_cases hi2 : i < @@B@@
          · rw [e2, colOf_lt G i hi2]
            exact List.mem_append_left _ (col0_mem i hi2)
          · apply List.mem_append_right
            rw [e2, List.mem_take_iff_getElem]
            refine ⟨i - @@B@@, by rw [List.length_map, List.length_range]; omega, ?_⟩
            rw [List.getElem_map, List.getElem_range]
            congr 1
            omega
        · have e2 : w = 0 := by
            rw [hw, ← ofBools_false rowsL]
            congr 1
            apply List.map_congr_left
            intro X _
            simp [hi]
          rw [e2]; exact List.mem_append_left _ (by decide)
    have e01 := e0.trans e1
    rcases huv with h | h
    · exact ⟨u, hin u hu, v, hin v hv, Or.inl (e01.trans h)⟩
    · exact ⟨u, hin u hu, v, hin v hv, Or.inr (e01.trans h)⟩
  have ht : @@GTG@@ ∈ (List.range G.length).map fun j => colOf G (@@B@@ + j) := by
    by_cases h1 : out < @@B@@
    · have := col0_mem out h1
      rw [← colOf_lt G out h1, htgt] at this
      exact absurd this (by decide)
    · by_cases h3 : out < @@B@@ + G.length
      · rw [List.mem_map]
        refine ⟨out - @@B@@, List.mem_range.mpr (by omega), ?_⟩
        rw [← htgt]
        congr 1
        omega
      · have := colOf_ge G out (by omega)
        rw [htgt] at this
        exact absurd this (by decide)
  have := freeN_main hc _ hfree ht
  rw [List.length_map, List.length_range] at this
  omega

