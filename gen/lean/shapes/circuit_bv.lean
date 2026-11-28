theorem ofBools_bits (w : BitVec @@ROWS@@) :
    ofBools ((List.range @@ROWS@@).map fun r => w.getLsbD r) = w.toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [ofBools_tb, map_getD]
  by_cases hi : i < @@ROWS@@
  · simp [hi, BitVec.getLsbD]
  · have h1 : w.toNat < 2 ^ i :=
      lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
    simp [hi, Nat.testBit_lt_two_pow h1]

def rowsX (x6 : BitVec @@ROWS@@) : List (List Bool) :=
  (List.range @@ROWS@@).map fun r => (baseW ++ [x6]).map fun w => w.getLsbD r

theorem rowsX_len (x6 : BitVec @@ROWS@@) : (rowsX x6).length = @@ROWS@@ := by
  unfold rowsX
  rw [List.length_map, List.length_range]

theorem baseW_len : baseW.length = @@B@@ := by decide

theorem rowsX_m (x6 : BitVec @@ROWS@@) {X : List Bool} (h : X ∈ rowsX x6) : X.length = @@B1@@ := by
  unfold rowsX at h
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
  rw [List.length_map, List.length_append, baseW_len]
  rfl

def colX (x6 : BitVec @@ROWS@@) (G : List PEqualNP.CircuitLowerBounds.Gate) (k : ℕ) : ℕ :=
  ofBools ((rowsX x6).map fun X => (G.foldl stepW X).getD k false)

theorem colX_in (x6 : BitVec @@ROWS@@) (G : List PEqualNP.CircuitLowerBounds.Gate) (i : ℕ)
    (h : i < @@B1@@) : colX x6 G i = ((baseW ++ [x6]).getD i 0).toNat := by
  rw [← ofBools_bits]
  unfold colX rowsX
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro r _
  show (List.foldl stepW ((baseW ++ [x6]).map fun w => w.getLsbD r) G).getD i false = _
  obtain ⟨t, h1, _⟩ := fold_app G ((baseW ++ [x6]).map fun w => w.getLsbD r)
  have hl : ((baseW ++ [x6]).map fun w => w.getLsbD r).length = @@B1@@ := by
    rw [List.length_map, List.length_append, baseW_len]
    rfl
  rw [h1, getD_app_lt _ _ _ (by rw [hl]; exact h)]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (baseW ++ [x6])[i]? <;> simp

theorem baseW_all : ((List.range @@B@@).all fun i => decide ((baseW.getD i 0).toNat ∈ base12)) = true := by
  decide +kernel

theorem colX_base (x6 : BitVec @@ROWS@@) (G : List PEqualNP.CircuitLowerBounds.Gate) (i : ℕ)
    (h : i < @@B@@) : colX x6 G i ∈ base12 := by
  rw [colX_in x6 G i (by omega)]
  have e : (baseW ++ [x6]).getD i 0 = baseW.getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [baseW_len]; exact h)]
  rw [e]
  exact of_decide_eq_true (List.all_eq_true.mp baseW_all i (List.mem_range.mpr h))

theorem colX_x6 (x6 : BitVec @@ROWS@@) (G : List PEqualNP.CircuitLowerBounds.Gate) :
    colX x6 G @@B@@ = x6.toNat := by
  rw [colX_in x6 G @@B@@ (by norm_num)]
  have e : (baseW ++ [x6]).getD @@B@@ 0 = x6 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [baseW_len])]
    simp [baseW_len]
  rw [e]

theorem colX_ge (x6 : BitVec @@ROWS@@) (G : List PEqualNP.CircuitLowerBounds.Gate) (k : ℕ)
    (h : @@B1@@ + G.length ≤ k) : colX x6 G k = 0 := by
  unfold colX
  rw [← ofBools_false (rowsX x6)]
  congr 1
  apply List.map_congr_left
  intro X hX
  obtain ⟨t, h1, h2⟩ := fold_app G X
  rw [h1]
  exact getD_ge _ _ (by rw [List.length_append, rowsX_m x6 hX, h2]; exact h)

theorem circ_bv (hc : NoStartH false @@N@@) (x6 : BitVec @@ROWS@@)
    (hx6 : ∃ u ∈ base12, ∃ v ∈ base12, x6.toNat = u &&& v ∨ x6.toNat = u ||| v)
    (G : List PEqualNP.CircuitLowerBounds.Gate) (hlen : G.length + 1 ≤ @@N@@)
    (hmono : ∀ g ∈ G, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) (out : ℕ) :
    colX x6 G out ≠ @@GTG@@ := by
  intro htgt
  have hfree : ∀ (j : ℕ)
      (hj : j < (x6.toNat :: (List.range G.length).map fun j => colX x6 G (@@B1@@ + j)).length),
      ∃ u ∈ base12 ++ (x6.toNat :: (List.range G.length).map fun j => colX x6 G (@@B1@@ + j)).take j,
      ∃ v ∈ base12 ++ (x6.toNat :: (List.range G.length).map fun j => colX x6 G (@@B1@@ + j)).take j,
        (x6.toNat :: (List.range G.length).map fun j => colX x6 G (@@B1@@ + j))[j] = u &&& v ∨
        (x6.toNat :: (List.range G.length).map fun j => colX x6 G (@@B1@@ + j))[j] = u ||| v := by
    intro j hj
    cases j with
    | zero =>
      obtain ⟨u, hu, v, hv, h⟩ := hx6
      exact ⟨u, List.mem_append_left _ hu, v, List.mem_append_left _ hv, h⟩
    | succ j =>
      have hjG : j < G.length := by
        rw [List.length_cons, List.length_map, List.length_range] at hj
        omega
      have e0 : (x6.toNat :: (List.range G.length).map fun j => colX x6 G (@@B1@@ + j))[j + 1]'hj =
          colX x6 G (@@B1@@ + j) := by
        rw [List.getElem_cons_succ, List.getElem_map, List.getElem_range]
      have e1 : colX x6 G (@@B1@@ + j) = ofBools ((rowsX x6).map fun X => G[j].op.eval
          (G[j].inputs.map fun i => decide (i < @@B1@@ + j) && (G.foldl stepW X).getD i false)) := by
        unfold colX
        congr 1
        apply List.map_congr_left
        intro X hX
        have := wires_spec G X j hjG
        rw [rowsX_m x6 hX] at this
        exact this
      obtain ⟨hop, hl2⟩ := hmono G[j] (List.getElem_mem hjG)
      obtain ⟨u, v, hu, hv, huv⟩ := gate_col (rowsX x6) (rowsX_len x6) G[j] hop hl2
        (fun i X => decide (i < @@B1@@ + j) && (G.foldl stepW X).getD i false)
      have hin : ∀ w : ℕ, (w = 0 ∨ w = @@GONES@@ ∨ ∃ i, w = ofBools ((rowsX x6).map
          (fun X => decide (i < @@B1@@ + j) && (G.foldl stepW X).getD i false))) →
          w ∈ base12 ++ (x6.toNat :: (List.range G.length).map
            fun j => colX x6 G (@@B1@@ + j)).take (j + 1) := by
        intro w hw
        rw [List.take_succ_cons]
        rcases hw with hw | hw | ⟨i, hw⟩
        · rw [hw]; exact List.mem_append_left _ (by decide)
        · rw [hw]; exact List.mem_append_left _ (by decide)
        · by_cases hi : i < @@B1@@ + j
          · have e2 : w = colX x6 G i := by
              rw [hw]
              unfold colX
              congr 1
              apply List.map_congr_left
              intro X _
              simp [hi]
            by_cases hi2 : i < @@B@@
            · rw [e2]
              exact List.mem_append_left _ (colX_base x6 G i hi2)
            · by_cases hi3 : i = @@B@@
              · rw [e2, hi3, colX_x6]
                exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl rfl))
              · apply List.mem_append_right
                apply List.mem_cons_of_mem
                rw [e2, List.mem_take_iff_getElem]
                refine ⟨i - @@B1@@, by simp; omega, ?_⟩
                rw [List.getElem_map, List.getElem_range]
                congr 1
                omega
          · have e2 : w = 0 := by
              rw [hw, ← ofBools_false (rowsX x6)]
              congr 1
              apply List.map_congr_left
              intro X _
              simp [hi]
            rw [e2]; exact List.mem_append_left _ (by decide)
      have e01 := e0.trans e1
      rcases huv with h | h
      · exact ⟨u, hin u hu, v, hin v hv, Or.inl (e01.trans h)⟩
      · exact ⟨u, hin u hu, v, hin v hv, Or.inr (e01.trans h)⟩
  have ht : @@GTG@@ ∈ x6.toNat :: (List.range G.length).map fun j => colX x6 G (@@B1@@ + j) := by
    by_cases h1 : out < @@B@@
    · have := colX_base x6 G out h1
      rw [htgt] at this
      exact absurd this (by decide)
    · by_cases h2 : out = @@B@@
      · rw [h2, colX_x6] at htgt
        exact List.mem_cons.mpr (Or.inl htgt.symm)
      · by_cases h3 : out < @@B1@@ + G.length
        · apply List.mem_cons_of_mem
          rw [List.mem_map]
          refine ⟨out - @@B1@@, List.mem_range.mpr (by omega), ?_⟩
          rw [← htgt]
          congr 1
          omega
        · have := colX_ge x6 G out (by omega)
          rw [htgt] at this
          exact absurd this (by decide)
  have := freeN_main hc _ hfree ht
  rw [List.length_cons, List.length_map, List.length_range] at this
  omega

theorem shape_gen (hc : NoStartH false @@N@@) (CAND X : List (BitVec @@ROWS@@)) (TG : BitVec @@ROWS@@)
    (hC : (CAND.all fun x => base12.any fun u => base12.any fun v =>
      (x.toNat == u &&& v) || (x.toNat == u ||| v)) = true)
    (hX : X = baseW) (hT : TG.toNat = @@GTG@@) :
    ∀ x6 ∈ CAND, ∀ (x8 : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 x8 →
      @@SMIN@@ ≤ x8.size → x8.size ≤ @@NM1@@ →
      ¬∀ (x12 : Fin @@ROWS@@), x8.eval (List.map (fun (x13 : BitVec @@ROWS@@) => x13.getLsbD ↑x12)
        (X ++ [x6])) = BitVec.getLsbD TG ↑x12 := by
  subst hX
  intro x6 hx6 C hmono _ hsize hall
  have hx : ∃ u ∈ base12, ∃ v ∈ base12, x6.toNat = u &&& v ∨ x6.toNat = u ||| v := by
    have h := List.all_eq_true.mp hC x6 hx6
    obtain ⟨u, hu, h⟩ := List.any_eq_true.mp h
    obtain ⟨v, hv, h⟩ := List.any_eq_true.mp h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    exact ⟨u, hu, v, hv, h⟩
  have hm : ∀ g ∈ C.gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    have := hmono g hg
    simpa using this
  have hsz : C.gates.length + 1 ≤ @@N@@ := by
    have : C.gates.length ≤ @@NM1@@ := hsize
    omega
  apply circ_bv hc x6 hx C.gates hsz hm C.output
  rw [← hT, ← ofBools_bits]
  unfold colX rowsX
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro r hr
  have hr' : r < @@ROWS@@ := List.mem_range.mp hr
  exact hall ⟨r, hr'⟩

theorem shape_sound (hc : NoStartH false @@N@@) :
    @@STATEMENT@@ :=
  shape_gen hc _ _ _ (by decide +kernel) rfl (by decide +kernel)
