
-- the cover check `chkA'` of all labels `1 .. K` at once: field `i` (bits `144 i ..`) holds
-- label `i`; prefix unions by shifted copies.

theorem subM_iff (h c : ℕ) : subM h c = true ↔ ∀ q, h.testBit q = true → c.testBit q = true := by
  unfold subM
  constructor
  · intro e q hq
    have e' : Nat.land h c = h := Nat.eq_of_beq_eq_true e
    have := tb_land h c q
    rw [e', hq] at this
    cases hc : c.testBit q
    · rw [hc] at this; exact absurd this (by decide)
    · rfl
  · intro H
    rw [land_sub h c H]
    exact Nat.beq_refl h

theorem chkA'_iff (bc hs cs K : ℕ) : ∀ n, n ≤ K → ∀ pre : ℕ,
    chkA' bc hs cs K n pre = true ↔ ∀ i, K - n < i → i ≤ K → ∀ q,
      (fld hs i).testBit q = true → bc.testBit q = true ∨ pre.testBit q = true ∨
        ∃ j, K - n < j ∧ j ≤ i ∧ (fld cs j).testBit q = true := by
  intro n
  induction n with
  | zero =>
    intro _ pre
    constructor
    · intro _ i h1 h2; omega
    · intro _; rfl
  | succ n ih =>
    intro hn pre
    show band (subM (fld hs (Nat.sub K n)) (Nat.lor bc (Nat.lor pre (fld cs (Nat.sub K n)))))
      (chkA' bc hs cs K n (Nat.lor pre (fld cs (Nat.sub K n)))) = true ↔ _
    rw [band_eq, Bool.and_eq_true, ih (by omega), subM_iff]
    simp only [tb_lor, Bool.or_eq_true]
    have eL : Nat.sub K n = K - n := rfl
    rw [eL]
    constructor
    · rintro ⟨h1, h2⟩ i hi1 hi2 q hq
      by_cases hiL : i = K - n
      · subst hiL
        rcases h1 q hq with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨K - n, by omega, le_refl _, h⟩)
      · rcases h2 i (by omega) hi2 q hq with h | (h | h) | ⟨j, hj1, hj2, hj⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨K - n, by omega, by omega, h⟩)
        · exact Or.inr (Or.inr ⟨j, by omega, hj2, hj⟩)
    · intro H
      refine ⟨fun q hq => ?_, fun i hi1 hi2 q hq => ?_⟩
      · rcases H (K - n) (by omega) (by omega) q hq with h | h | ⟨j, hj1, hj2, hj⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · have : j = K - n := by omega
          subst this
          exact Or.inr (Or.inr hj)
      · rcases H i (by omega) hi2 q hq with h | h | ⟨j, hj1, hj2, hj⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inl h))
        · by_cases hjL : j = K - n
          · subst hjL
            exact Or.inr (Or.inl (Or.inr hj))
          · exact Or.inr (Or.inr ⟨j, by omega, hj2, hj⟩)

theorem orSL_step {Z Y : ℕ} {P : ℕ → Prop} (s : ℕ)
    (h : ∀ q, Z.testBit q = true ↔ ∃ i, P i ∧ i ≤ q ∧ Y.testBit (q - i) = true) (q : ℕ) :
    (orSL Z s).testBit q = true ↔
      ∃ i, (P i ∨ (s ≤ i ∧ P (i - s))) ∧ i ≤ q ∧ Y.testBit (q - i) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, h, h]
  constructor
  · rintro (⟨i, hi, hq, hx⟩ | ⟨hs, i, hi, hq, hx⟩)
    · exact ⟨i, Or.inl hi, hq, hx⟩
    · refine ⟨s + i, Or.inr ⟨by omega, by simpa using hi⟩, by omega, ?_⟩
      rwa [show q - (s + i) = q - s - i by omega]
  · rintro ⟨i, hi | ⟨hs, hi⟩, hq, hx⟩
    · exact Or.inl ⟨i, hi, hq, hx⟩
    · exact Or.inr ⟨by omega, i - s, hi, by omega, by rwa [show q - s - (i - s) = q - i by omega]⟩

theorem tbL_base (Y q : ℕ) : Y.testBit q = true ↔ ∃ i, i = 0 ∧ i ≤ q ∧ Y.testBit (q - i) = true :=
  ⟨fun h => ⟨0, rfl, by omega, by simpa using h⟩, fun ⟨i, hi, _, h⟩ => by subst hi; simpa using h⟩

/-- copies of field `i` into the fields `i .. i + 15`. -/
def spr (x : ℕ) : ℕ := orSL (orSL (orSL (orSL x 144) 288) 576) 1152

theorem spr_tb (x p : ℕ) : (spr x).testBit p = true ↔
    ∃ d, (d % 144 = 0 ∧ d ≤ 2160) ∧ d ≤ p ∧ x.testBit (p - d) = true := by
  unfold spr
  rw [orSL_step 1152 (orSL_step 576 (orSL_step 288 (orSL_step 144 (tbL_base x))))]
  exact exists_congr fun d => and_congr_left' (by omega)

/-- all-ones in the fields `1 .. K`. -/
def repF (K : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ) 0 (fun n ih => Nat.lor ih (Nat.shiftLeft full (Nat.mul 144 (Nat.succ n)))) K

theorem repF_tb (K p : ℕ) : (repF K).testBit p = true ↔ 144 ≤ p ∧ p < 144 * (K + 1) := by
  induction K with
  | zero =>
    show (0 : ℕ).testBit p = true ↔ _
    rw [Nat.zero_testBit]
    constructor
    · intro h; exact absurd h (by decide)
    · intro h; omega
  | succ n ih =>
    show (Nat.lor (repF n) (Nat.shiftLeft full (Nat.mul 144 (Nat.succ n)))).testBit p = true ↔ _
    have e : (Nat.shiftLeft full (Nat.mul 144 (Nat.succ n))).testBit p =
        (decide (p ≥ 144 * (n + 1)) && full.testBit (p - 144 * (n + 1))) := by
      show (full <<< (144 * (n + 1))).testBit p = _
      rw [Nat.testBit_shiftLeft]
    rw [tb_lor, Bool.or_eq_true, ih, e, full_tb, Bool.and_eq_true, decide_eq_true_eq,
      decide_eq_true_eq]
    constructor
    · intro h; omega
    · intro h; omega

/-- `chkA' bc hs cs K K 0` for `1 < K < 16`, by whole-number operations. -/
def chkS (bc hs cs K : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) (chkA' bc hs cs K K 0)
    ((fun MK => Nat.beq (Nat.land (Nat.land hs MK)
        (Nat.xor (Nat.lor (Nat.land (spr (Nat.land bc full)) MK) (spr (Nat.land cs MK))) MK)) 0)
      (repF K))
    (band (Nat.blt 1 K) (Nat.blt K 16))

theorem chkS_eq (bc hs cs K : ℕ) : chkS bc hs cs K = chkA' bc hs cs K K 0 := by
  unfold chkS
  cases hK : band (Nat.blt 1 K) (Nat.blt K 16)
  · rfl
  · rw [band_eq, Bool.and_eq_true] at hK
    have hK' : K < 16 := by
      have h := hK.2
      simp only [Nat.blt_eq] at h
      exact h
    show Nat.beq (Nat.land (Nat.land hs (repF K))
        (Nat.xor (Nat.lor (Nat.land (spr (Nat.land bc full)) (repF K)) (spr (Nat.land cs (repF K))))
          (repF K))) 0 = chkA' bc hs cs K K 0
    apply Bool.eq_iff_iff.mpr
    rw [chkA'_iff bc hs cs K K le_rfl 0]
    have bits : ∀ p, (Nat.land (Nat.land hs (repF K))
        (Nat.xor (Nat.lor (Nat.land (spr (Nat.land bc full)) (repF K)) (spr (Nat.land cs (repF K))))
          (repF K))).testBit p = true ↔
        (hs.testBit p = true ∧ (144 ≤ p ∧ p < 144 * (K + 1))) ∧
          ¬ (bc.testBit (p % 144) = true ∨
            ∃ j, 1 ≤ j ∧ j ≤ p / 144 ∧ cs.testBit (144 * j + p % 144) = true) := by
      intro p
      rw [tb_land, tb_land, tb_xor, tb_lor, tb_land, Bool.and_eq_true, Bool.and_eq_true]
      rw [← repF_tb K p]
      cases hm : (repF K).testBit p
      · simp
      · rw [repF_tb] at hm
        have hb : (spr (Nat.land bc full)).testBit p = bc.testBit (p % 144) := by
          apply Bool.eq_iff_iff.mpr
          rw [spr_tb]
          constructor
          · rintro ⟨d, ⟨hd1, hd2⟩, hd3, hx⟩
            rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hx
            rw [show p % 144 = p - d by omega]
            exact hx.1
          · intro h
            refine ⟨p - p % 144, ⟨by omega, by omega⟩, by omega, ?_⟩
            rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by rwa [show p - (p - p % 144) = p % 144 by omega], by omega⟩
        have hc : (spr (Nat.land cs (repF K))).testBit p = true ↔
            ∃ j, 1 ≤ j ∧ j ≤ p / 144 ∧ cs.testBit (144 * j + p % 144) = true := by
          rw [spr_tb]
          constructor
          · rintro ⟨d, ⟨hd1, hd2⟩, hd3, hx⟩
            rw [tb_land, Bool.and_eq_true, repF_tb] at hx
            refine ⟨(p - d) / 144, by omega, by omega, ?_⟩
            rw [show 144 * ((p - d) / 144) + p % 144 = p - d by omega]
            exact hx.1
          · rintro ⟨j, hj1, hj2, hx⟩
            refine ⟨p - (144 * j + p % 144), ⟨by omega, by omega⟩, by omega, ?_⟩
            rw [tb_land, Bool.and_eq_true, repF_tb, show p - (p - (144 * j + p % 144)) =
              144 * j + p % 144 by omega]
            exact ⟨hx, by omega, by omega⟩
        rw [hb]
        cases h1 : hs.testBit p <;> cases h2 : bc.testBit (p % 144) <;>
          cases h3 : (spr (Nat.land cs (repF K))).testBit p <;> simp_all
    constructor
    · intro H i hi1 hi2 q hq
      rw [fld_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
      have e0 := Nat.eq_of_beq_eq_true H
      have hp := (bits (144 * i + q)).not.mp (by rw [e0, Nat.zero_testBit]; decide)
      have hq1 : (144 * i + q) % 144 = q := by omega
      have hq2 : (144 * i + q) / 144 = i := by omega
      rw [hq1, hq2] at hp
      by_contra hn
      apply hp
      refine ⟨⟨hq.1, by omega, by omega⟩, ?_⟩
      rintro (h | ⟨j, hj1, hj2, hj⟩)
      · exact hn (Or.inl h)
      · refine hn (Or.inr (Or.inr ⟨j, by omega, hj2, ?_⟩))
        rw [fld_tb, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hj, hq.2⟩
    · intro H
      have hz : Nat.land (Nat.land hs (repF K))
          (Nat.xor (Nat.lor (Nat.land (spr (Nat.land bc full)) (repF K))
            (spr (Nat.land cs (repF K)))) (repF K)) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro p
        rw [Nat.zero_testBit]
        cases hx : (Nat.land (Nat.land hs (repF K))
          (Nat.xor (Nat.lor (Nat.land (spr (Nat.land bc full)) (repF K))
            (spr (Nat.land cs (repF K)))) (repF K))).testBit p
        · rfl
        · obtain ⟨⟨hh, hp1, hp2⟩, hn⟩ := (bits p).mp hx
          exfalso
          apply hn
          have hfl : (fld hs (p / 144)).testBit (p % 144) = true := by
            rw [fld_tb, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by rwa [show 144 * (p / 144) + p % 144 = p by omega], Nat.mod_lt _ (by norm_num)⟩
          rcases H (p / 144) (by omega) (by omega) (p % 144) hfl with h | h | ⟨j, hj1, hj2, hj⟩
          · exact Or.inl h
          · rw [Nat.zero_testBit] at h; exact absurd h (by decide)
          · rw [fld_tb, Bool.and_eq_true] at hj
            exact Or.inr ⟨j, by omega, hj2, hj.1⟩
      rw [hz]
      rfl

/-- `tryL'` with the whole-number cover check. -/
def tryS (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs n : ℕ) : Bool :=
  @Nat.rec (fun _ => Bool) false
    (fun n ih => bor
      (band (Nat.beq (Nat.land (fld us (Nat.sub K n)) h) 0)
        (band (chkS bc (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a) K)
          (cont (put us (Nat.sub K n) h)
            (put hs (Nat.sub K n) (hull (Nat.lor (fld us (Nat.sub K n)) h)))
            (put cs (Nat.sub K n) a))))
      ih) n

theorem tryS_eq (K bc a h : ℕ) (cont : ℕ → ℕ → ℕ → Bool) (us hs cs n : ℕ) :
    tryS K bc a h cont us hs cs n = tryL' K bc a h cont us hs cs n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show bor (band _ (band (chkS _ _ _ K) _)) (tryS K bc a h cont us hs cs n) =
      bor (band _ (band (chkA' _ _ _ K K 0) _)) (tryL' K bc a h cont us hs cs n)
    rw [chkS_eq, ih]

def goS (K base : ℕ) (l : List ℕ) : ℕ → ℕ → ℕ → Bool :=
  @List.rec ℕ (fun _ => ℕ → ℕ → ℕ → Bool) (fun _ _ _ => true)
    (fun it rest ih us hs cs =>
      tryS K (Nat.lor base (orA' rest)) (fld it 0) (fld it 1) ih us hs cs (Nat.succ K)) l

theorem goS_eq (K base : ℕ) (l : List ℕ) : goS K base l = go' K base l := by
  induction l with
  | nil => rfl
  | cons it rest ih =>
    funext us hs cs
    show tryS K (Nat.lor base (orA' rest)) (fld it 0) (fld it 1) (goS K base rest) us hs cs
      (Nat.succ K) = tryL' K (Nat.lor base (orA' rest)) (fld it 0) (fld it 1) (go' K base rest)
      us hs cs (Nat.succ K)
    rw [tryS_eq, ih]

def classQS (K : ℕ) (as : List ℕ) : Bool :=
  (fun t => (fun t2 => (fun items =>
      goS K (fcov' t t2 as)
        (@Bool.rec (fun _ => List ℕ) items (sortD' items items) (Nat.blt 1 K)) 0 0 0)
    (vs' t t2 as)) (tw' (mapP' t as) 0 0)) (tw' as 0 0)

def classPS (l : List ℕ) (k : ℕ) : Bool := classQS (Nat.sub (Nat.succ k) (len' l)) (mapW' l)

theorem classPS_eq : classPS = classP' := by
  funext l k
  show goS _ _ _ 0 0 0 = go' _ _ _ 0 0 0
  rw [goS_eq]
