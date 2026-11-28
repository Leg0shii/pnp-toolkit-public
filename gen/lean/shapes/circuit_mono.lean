theorem freeN_key (t : List ℕ)
    (h : ∀ (j : ℕ) (hj : j < t.length), ∃ u ∈ base12 ++ t.take j, ∃ v ∈ base12 ++ t.take j,
      t[j] = u &&& v ∨ t[j] = u ||| v) :
    ∀ k, k ≤ t.length → ∃ s : List ℕ, Tr false s ∧ s.length ≤ k ∧
      ∀ x ∈ t.take k, x ∈ base12 ++ s := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨[], Tr.nil, le_rfl, fun x hx => by simp at hx⟩
  | succ k ih =>
    intro hk
    obtain ⟨s, hs, hl, hm⟩ := ih (by omega)
    have hk' : k < t.length := by omega
    obtain ⟨u, hu, v, hv, hop⟩ := h k hk'
    have hmem : ∀ y ∈ base12 ++ t.take k, y ∈ base12 ++ s := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact List.mem_append_left _ hy
      · exact hm y hy
    have hbd : ∀ y ∈ base12 ++ s, y < @@GPOW@@ := by
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact base12_lt y hy
      · exact hs.bound y hy
    have hlt : t[k] < @@GPOW@@ := by
      have hu' := hbd u (hmem u hu)
      have hv' := hbd v (hmem v hv)
      have e : (@@GPOW@@ : ℕ) = 2 ^ @@ROWS@@ := by norm_num
      rcases hop with e1 | e1
      · rw [e1]; exact lt_of_le_of_lt Nat.and_le_left hu'
      · rw [e1, e]; rw [e] at hu' hv'; exact Nat.or_lt_two_pow hu' hv'
    have htk : t.take (k + 1) = t.take k ++ [t[k]] := by
      rw [List.take_succ_eq_append_getElem hk']
    by_cases hin : t[k] ∈ base12 ++ s
    · refine ⟨s, hs, by omega, ?_⟩
      intro x hx
      rw [htk] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hm x hx
      · rw [List.mem_singleton.mp hx]; exact hin
    · refine ⟨s ++ [t[k]], ?_, by simp; omega, ?_⟩
      · refine Tr.snoc s _ hs hlt ?_ ⟨u, hmem u hu, v, hmem v hv, hop⟩
        intro d hd
        show Nat.beq _ d = false
        rw [beq_false_iff]
        intro he
        exact hin (he ▸ hd)
      · intro x hx
        rw [htk] at hx
        rcases List.mem_append.mp hx with hx | hx
        · rcases List.mem_append.mp (hm x hx) with h1 | h1
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_append_left _ h1)
        · rw [List.mem_singleton.mp hx]
          exact List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))

theorem freeN_main (hc : NoStartH false @@N@@) (t : List ℕ)
    (h : ∀ (j : ℕ) (hj : j < t.length), ∃ u ∈ base12 ++ t.take j, ∃ v ∈ base12 ++ t.take j,
      t[j] = u &&& v ∨ t[j] = u ||| v)
    (ht : @@GTG@@ ∈ t) : @@N@@ + 1 ≤ t.length := by
  by_contra hlt
  obtain ⟨s, hs, hl, hm⟩ := freeN_key t h t.length le_rfl
  have h1 := hm @@GTG@@ (by rw [List.take_length]; exact ht)
  rcases List.mem_append.mp h1 with h2 | h2
  · exact absurd h2 (by decide)
  · exact no_trace hc hs (by omega) h2

def ofBools : List Bool → ℕ
  | [] => 0
  | b :: l => Nat.bit b (ofBools l)

theorem ofBools_tb : ∀ (l : List Bool) (i : ℕ), (ofBools l).testBit i = l.getD i false := by
  intro l
  induction l with
  | nil => intro i; simp [ofBools]
  | cons b l ih =>
    intro i
    cases i with
    | zero => simp [ofBools]
    | succ i => simp [ofBools, Nat.testBit_bit_succ, ih]

theorem map_getD {α : Type} (L : List α) (f : α → Bool) (i : ℕ) :
    (L.map f).getD i false = (L[i]?.map f).getD false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]

theorem ofBools_and {α : Type} (L : List α) (f g : α → Bool) :
    ofBools (L.map fun X => f X && g X) = ofBools (L.map f) &&& ofBools (L.map g) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, ofBools_tb, ofBools_tb, ofBools_tb, map_getD, map_getD, map_getD]
  cases L[i]? <;> simp

theorem ofBools_or {α : Type} (L : List α) (f g : α → Bool) :
    ofBools (L.map fun X => f X || g X) = ofBools (L.map f) ||| ofBools (L.map g) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, ofBools_tb, ofBools_tb, ofBools_tb, map_getD, map_getD, map_getD]
  cases L[i]? <;> simp

theorem ofBools_false {α : Type} (L : List α) : ofBools (L.map fun _ => false) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [ofBools_tb, map_getD]
  cases L[i]? <;> simp

theorem ofBools_true {α : Type} (L : List α) (hL : L.length = @@ROWS@@) :
    ofBools (L.map fun _ => true) = @@GONES@@ := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e : (@@GONES@@ : ℕ) = 2 ^ @@ROWS@@ - 1 := by norm_num
  rw [ofBools_tb, map_getD, e, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < @@ROWS@@
  · have h1 : i < L.length := by omega
    simp [h1, hi]
  · have h1 : L.length ≤ i := by omega
    simp [h1, hi]

def stepW (w : List Bool) (g : PEqualNP.CircuitLowerBounds.Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem fold_app : ∀ (G : List PEqualNP.CircuitLowerBounds.Gate) (X : List Bool),
    ∃ t : List Bool, G.foldl stepW X = X ++ t ∧ t.length = G.length := by
  intro G
  induction G with
  | nil => intro X; exact ⟨[], by simp, rfl⟩
  | cons g G ih =>
    intro X
    obtain ⟨t, h1, h2⟩ := ih (stepW X g)
    refine ⟨g.op.eval (g.inputs.map fun i => X.getD i false) :: t, ?_, ?_⟩
    · show List.foldl stepW (stepW X g) G = _
      rw [h1]
      show (X ++ [_]) ++ t = _
      rw [List.append_assoc]
      rfl
    · rw [List.length_cons, List.length_cons, h2]

theorem getD_app_lt (X t : List Bool) (i : ℕ) (h : i < X.length) :
    (X ++ t).getD i false = X.getD i false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_ge (X : List Bool) (i : ℕ) (h : X.length ≤ i) : X.getD i false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

theorem wires_spec : ∀ (G : List PEqualNP.CircuitLowerBounds.Gate) (X : List Bool) (j : ℕ)
    (hj : j < G.length), (G.foldl stepW X).getD (X.length + j) false =
      G[j].op.eval (G[j].inputs.map fun i =>
        decide (i < X.length + j) && (G.foldl stepW X).getD i false) := by
  intro G
  induction G with
  | nil => intro X j hj; exact absurd hj (by simp)
  | cons g G ih =>
    intro X j hj
    obtain ⟨t, h1, h2⟩ := fold_app G (stepW X g)
    have hfold : List.foldl stepW X (g :: G) = List.foldl stepW (stepW X g) G := rfl
    have hY : (stepW X g).length = X.length + 1 := by
      unfold stepW
      rw [List.length_append, List.length_singleton]
    cases j with
    | zero =>
      have e1 : (List.foldl stepW X (g :: G)).getD (X.length + 0) false =
          g.op.eval (g.inputs.map fun i => X.getD i false) := by
        rw [hfold, h1, Nat.add_zero, getD_app_lt _ _ _ (by rw [hY]; omega)]
        unfold stepW
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _)]
        simp
      have e2 : (fun i => decide (i < X.length + 0) && (List.foldl stepW X (g :: G)).getD i false) =
          fun i => X.getD i false := by
        funext i
        rw [hfold, h1, Nat.add_zero]
        by_cases hi : i < X.length
        · rw [getD_app_lt _ _ _ (by rw [hY]; omega)]
          unfold stepW
          rw [getD_app_lt _ _ _ hi]
          simp [hi]
        · rw [getD_ge X i (by omega)]
          simp [hi]
      rw [e1]
      show _ = g.op.eval (g.inputs.map _)
      rw [e2]
    | succ j =>
      have hj' : j < G.length := by
        rw [List.length_cons] at hj
        omega
      have e : X.length + (j + 1) = (stepW X g).length + j := by rw [hY]; omega
      have := ih (stepW X g) j hj'
      rw [hfold, e]
      exact this

def inpOf (a : ℕ) : List Bool :=
  (List.ofFn fun (i : Fin @@NIN@@) => a.testBit ↑i) ++ [a.testBit @@A0@@ || a.testBit @@A1@@]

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

theorem gate_col {α : Type} (L : List α) (hL : L.length = @@ROWS@@)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or)
    (hlen : g.inputs.length ≤ 2) (c : ℕ → α → Bool) :
    ∃ u v : ℕ, (u = 0 ∨ u = @@GONES@@ ∨ ∃ i, u = ofBools (L.map (c i))) ∧
      (v = 0 ∨ v = @@GONES@@ ∨ ∃ i, v = ofBools (L.map (c i))) ∧
      (ofBools (L.map fun X => g.op.eval (g.inputs.map fun i => c i X)) = u &&& v ∨
       ofBools (L.map fun X => g.op.eval (g.inputs.map fun i => c i X)) = u ||| v) := by
  obtain ⟨op, inputs⟩ := g
  simp only at hop hlen
  rcases inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, rest⟩⟩⟩
  · rcases hop with hop | hop <;> subst hop
    · refine ⟨@@GONES@@, @@GONES@@, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), Or.inl ?_⟩
      show ofBools (L.map fun _ => true) = _
      rw [ofBools_true L hL]
      decide
    · refine ⟨0, 0, Or.inl rfl, Or.inl rfl, Or.inr ?_⟩
      show ofBools (L.map fun _ => false) = _
      rw [ofBools_false L]
      decide
  · rcases hop with hop | hop <;> subst hop
    · refine ⟨_, _, Or.inr (Or.inr ⟨i, rfl⟩), Or.inr (Or.inr ⟨i, rfl⟩), Or.inl ?_⟩
      rw [← ofBools_and]
      congr 1
      apply List.map_congr_left
      intro X _
      simp [PEqualNP.CircuitLowerBounds.GateOp.eval]
    · refine ⟨_, _, Or.inr (Or.inr ⟨i, rfl⟩), Or.inr (Or.inr ⟨i, rfl⟩), Or.inr ?_⟩
      rw [← ofBools_or]
      congr 1
      apply List.map_congr_left
      intro X _
      simp [PEqualNP.CircuitLowerBounds.GateOp.eval]
  · rcases hop with hop | hop <;> subst hop
    · refine ⟨_, _, Or.inr (Or.inr ⟨i, rfl⟩), Or.inr (Or.inr ⟨j, rfl⟩), Or.inl ?_⟩
      rw [← ofBools_and]
      congr 1
      apply List.map_congr_left
      intro X _
      simp [PEqualNP.CircuitLowerBounds.GateOp.eval]
    · refine ⟨_, _, Or.inr (Or.inr ⟨i, rfl⟩), Or.inr (Or.inr ⟨j, rfl⟩), Or.inr ?_⟩
      rw [← ofBools_or]
      congr 1
      apply List.map_congr_left
      intro X _
      simp [PEqualNP.CircuitLowerBounds.GateOp.eval]
  · simp only [List.length_cons] at hlen
    omega

theorem circ_trace (hc : NoStartH false @@N@@) (G : List PEqualNP.CircuitLowerBounds.Gate)
    (hlen : G.length = @@N@@)
    (hmono : ∀ g ∈ G, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) :
    colOf G @@OUT@@ ≠ @@GTG@@ := by
  intro htgt
  have hfree : ∀ (j : ℕ) (hj : j < ((List.range @@N@@).map fun j => colOf G (@@B@@ + j)).length),
      ∃ u ∈ base12 ++ ((List.range @@N@@).map fun j => colOf G (@@B@@ + j)).take j,
      ∃ v ∈ base12 ++ ((List.range @@N@@).map fun j => colOf G (@@B@@ + j)).take j,
        ((List.range @@N@@).map fun j => colOf G (@@B@@ + j))[j] = u &&& v ∨
        ((List.range @@N@@).map fun j => colOf G (@@B@@ + j))[j] = u ||| v := by
    intro j hj
    have hjN : j < @@N@@ := by simpa using hj
    have hjG : j < G.length := by omega
    have e0 : ((List.range @@N@@).map fun j => colOf G (@@B@@ + j))[j]'hj = colOf G (@@B@@ + j) := by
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
        w ∈ base12 ++ ((List.range @@N@@).map fun j => colOf G (@@B@@ + j)).take j := by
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
            refine ⟨i - @@B@@, by simp; omega, ?_⟩
            simp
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
  have ht : @@GTG@@ ∈ (List.range @@N@@).map fun j => colOf G (@@B@@ + j) := by
    rw [List.mem_map]
    exact ⟨@@NM1@@, List.mem_range.mpr (by norm_num), htgt⟩
  have := freeN_main hc _ hfree ht
  simp at this

theorem shape_gen (hc : NoStartH false @@N@@) (Q1 Q2 : PEqualNP.CircuitLowerBounds.Circuit → Prop)
    (EL NL : List ℕ) (hE : EL = eRows) (hN : NL = nRows) :
    ∀ (x3 : PEqualNP.CircuitLowerBounds.Circuit), x3.gates.length = @@N@@ →
      PEqualNP.MetaComplexity.Monotone2 x3 → x3.output = @@OUT@@ → Q1 x3 → Q2 x3 →
      (∀ x9 ∈ EL, x3.eval ((List.ofFn fun (x4 : Fin @@NIN@@) => x9.testBit ↑x4) ++
        [x9.testBit @@A0@@ || x9.testBit @@A1@@]) = Bool.true) →
      ¬∀ x10 ∈ NL, x3.eval ((List.ofFn fun (x4 : Fin @@NIN@@) => x10.testBit ↑x4) ++
        [x10.testBit @@A0@@ || x10.testBit @@A1@@]) = Bool.false := by
  subst hE hN
  intro C hlen hmono hout _ _ hE hN
  have hm : ∀ g ∈ C.gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨
      g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2 := by
    intro g hg
    have := hmono g hg
    simpa using this
  apply circ_trace hc C.gates hlen hm
  have hev : ∀ a : ℕ, (C.gates.foldl stepW (inpOf a)).getD @@OUT@@ false = C.eval (inpOf a) := by
    intro a
    show _ = (C.wires (inpOf a)).getD C.output false
    rw [hout]
    rfl
  unfold colOf rowsL
  rw [List.map_map, List.map_append]
  have h1 : eRows.map ((fun X => (C.gates.foldl stepW X).getD @@OUT@@ false) ∘ inpOf) =
      eRows.map fun _ => true := by
    apply List.map_congr_left
    intro a ha
    show (C.gates.foldl stepW (inpOf a)).getD @@OUT@@ false = true
    rw [hev]; exact hE a ha
  have h2 : nRows.map ((fun X => (C.gates.foldl stepW X).getD @@OUT@@ false) ∘ inpOf) =
      nRows.map fun _ => false := by
    apply List.map_congr_left
    intro a ha
    show (C.gates.foldl stepW (inpOf a)).getD @@OUT@@ false = false
    rw [hev]; exact hN a ha
  rw [h1, h2]
  decide +kernel

theorem shape_sound (hc : NoStartH false @@N@@) :
    @@STATEMENT@@ :=
  shape_gen hc _ _ _ _ rfl rfl
