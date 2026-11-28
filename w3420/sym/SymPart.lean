-- SYMMETRY: the 4 row permutations induced by the automorphisms of the graph that fix {0,3}
-- (search/aut.json).  They permute bits 0..11 among themselves and bits 12..23 among themselves,
-- map `base12` onto itself (single base words are NOT fixed) and fix 4095.
-- Each one is an involution, written as a product of delta swaps (sym/mkperm.py).

/-- delta swap: exchanges bit `j` with bit `j + d` for every `j` in the mask `mk`. -/
def dsw (mk d x : ℕ) : ℕ :=
  Nat.xor (Nat.xor x (Nat.land (Nat.xor (Nat.shiftRight x d) x) mk))
    (Nat.shiftLeft (Nat.land (Nat.xor (Nat.shiftRight x d) x) mk) d)

/-- hand `f` the evaluated numeral of `x` (kernel: arguments are substituted unevaluated). -/
def letN (x : ℕ) (f : ℕ → ℕ) : ℕ := @Nat.rec (fun _ => ℕ) (f 0) (fun p _ => f (Nat.succ p)) x

theorem letN_eq (x : ℕ) (f : ℕ → ℕ) : letN x f = f x := by
  cases x <;> rfl

def sig1 (x : ℕ) : ℕ :=
  letN (dsw 32768 2 x) fun x => letN (dsw 192 3 x) fun x => letN (dsw 1 5 x) fun x =>
  letN (dsw 4 6 x) fun x => letN (dsw 65536 7 x) fun x => letN (dsw 16384 8 x) fun x => dsw 2 10 x

def sig2 (x : ℕ) : ℕ :=
  letN (dsw 584 1 x) fun x => letN (dsw 1 2 x) fun x => letN (dsw 16416 3 x) fun x =>
  letN (dsw 98304 7 x) fun x => dsw 12288 8 x

def sig3 (x : ℕ) : ℕ :=
  letN (dsw 16392 1 x) fun x => letN (dsw 128 2 x) fun x => letN (dsw 4 3 x) fun x =>
  letN (dsw 64 4 x) fun x => letN (dsw 131072 5 x) fun x => letN (dsw 12289 8 x) fun x => dsw 2 10 x

/-- `f` permutes the bits of a word, inside the blocks 0..11, 12..23 and 24.. -/
def BitPerm (f : ℕ → ℕ) : Prop :=
  ∃ p : ℕ → ℕ, (∀ j, ∃ i, p i = j) ∧ (∀ i, p i < 12 ↔ i < 12) ∧ (∀ i, p i < 24 ↔ i < 24) ∧
    ∀ x i, (f x).testBit i = x.testBit (p i)

theorem BitPerm.comp {f g : ℕ → ℕ} (hf : BitPerm f) (hg : BitPerm g) :
    BitPerm (fun x => f (g x)) := by
  obtain ⟨p, ps, p12, p24, pe⟩ := hf
  obtain ⟨q, qs, q12, q24, qe⟩ := hg
  refine ⟨fun i => q (p i), ?_, fun i => (q12 (p i)).trans (p12 i),
    fun i => (q24 (p i)).trans (p24 i), fun x i => by rw [pe, qe]⟩
  intro j
  obtain ⟨i, hi⟩ := qs j
  obtain ⟨i', hi'⟩ := ps i
  exact ⟨i', by show q (p i') = j; rw [hi', hi]⟩

/-- the bit permutation of `dsw mk d`. -/
def dpi (mk d i : ℕ) : ℕ :=
  if mk.testBit i = true then i + d else if d ≤ i ∧ mk.testBit (i - d) = true then i - d else i

theorem dpi_a (mk d i : ℕ) (h : mk.testBit i = true) : dpi mk d i = i + d := by
  simp only [dpi, h, ite_true]

theorem dpi_b (mk d i : ℕ) (h : mk.testBit i = false) (h2 : d ≤ i) (h3 : mk.testBit (i - d) = true) :
    dpi mk d i = i - d := by
  simp only [dpi, h, h2, h3, Bool.false_eq_true, ite_false, and_self, ite_true]

theorem dpi_c (mk d i : ℕ) (h : mk.testBit i = false) (h2 : ¬ (d ≤ i ∧ mk.testBit (i - d) = true)) :
    dpi mk d i = i := by
  simp only [dpi, h, h2, Bool.false_eq_true, ite_false]

theorem dsw_perm (mk d : ℕ) (h1 : mk < 16777216)
    (h2 : ∀ i, i < 24 → mk.testBit i = true →
      (i + d < 12 ∨ (12 ≤ i ∧ i + d < 24)) ∧ mk.testBit (i + d) = false) : BitPerm (dsw mk d) := by
  have hm : ∀ i, mk.testBit i = true → i < 24 := by
    intro i hi
    by_contra hc
    have h3 : mk < 2 ^ i :=
      lt_of_lt_of_le h1 (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hc)))
    rw [Nat.testBit_lt_two_pow h3] at hi
    exact Bool.noConfusion hi
  have key : ∀ i, mk.testBit i = true →
      (i + d < 12 ∨ (12 ≤ i ∧ i + d < 24)) ∧ mk.testBit (i + d) = false :=
    fun i hi => h2 i (hm i hi) hi
  have key2 : ∀ i, mk.testBit i = true → d ≤ i → mk.testBit (i - d) = false := by
    intro i hi hd
    cases hc : mk.testBit (i - d)
    · rfl
    · have h3 := (key (i - d) hc).2
      rw [Nat.sub_add_cancel hd, hi] at h3
      exact Bool.noConfusion h3
  -- the three cases of a position
  have cases3 : ∀ i, (mk.testBit i = true ∧ (d ≤ i → mk.testBit (i - d) = false)) ∨
      (mk.testBit i = false ∧ d ≤ i ∧ mk.testBit (i - d) = true) ∨
      (mk.testBit i = false ∧ ¬ (d ≤ i ∧ mk.testBit (i - d) = true)) := by
    intro i
    cases hi : mk.testBit i
    · by_cases hi2 : d ≤ i ∧ mk.testBit (i - d) = true
      · exact Or.inr (Or.inl ⟨rfl, hi2⟩)
      · exact Or.inr (Or.inr ⟨rfl, hi2⟩)
    · exact Or.inl ⟨rfl, key2 i hi⟩
  refine ⟨dpi mk d, ?_, ?_, ?_, ?_⟩
  · intro j
    rcases cases3 j with ⟨hj, _⟩ | ⟨hj, hd, hj2⟩ | ⟨hj, hj2⟩
    · refine ⟨j + d, ?_⟩
      rw [dpi_b mk d (j + d) (key j hj).2 (Nat.le_add_left d j) (by rw [Nat.add_sub_cancel]; exact hj),
        Nat.add_sub_cancel]
    · refine ⟨j - d, ?_⟩
      rw [dpi_a mk d (j - d) hj2, Nat.sub_add_cancel hd]
    · exact ⟨j, dpi_c mk d j hj hj2⟩
  · intro i
    rcases cases3 i with ⟨hi, _⟩ | ⟨hi, hd, hi2⟩ | ⟨hi, hi2⟩
    · rw [dpi_a mk d i hi]
      have h3 := (key i hi).1
      omega
    · rw [dpi_b mk d i hi hd hi2]
      have h3 := (key (i - d) hi2).1
      omega
    · rw [dpi_c mk d i hi hi2]
  · intro i
    rcases cases3 i with ⟨hi, _⟩ | ⟨hi, hd, hi2⟩ | ⟨hi, hi2⟩
    · rw [dpi_a mk d i hi]
      have h3 := (key i hi).1
      omega
    · rw [dpi_b mk d i hi hd hi2]
      have h3 := (key (i - d) hi2).1
      omega
    · rw [dpi_c mk d i hi hi2]
  · intro x i
    show ((x ^^^ ((x >>> d ^^^ x) &&& mk)) ^^^ (((x >>> d ^^^ x) &&& mk) <<< d)).testBit i =
      x.testBit (dpi mk d i)
    rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight]
    rcases cases3 i with ⟨hi, hi2⟩ | ⟨hi, hd, hi2⟩ | ⟨hi, hi2⟩
    · rw [dpi_a mk d i hi, hi, Nat.add_comm d i]
      by_cases hd : d ≤ i
      · rw [hi2 hd]
        cases x.testBit i <;> cases x.testBit (i + d) <;> simp
      · have e : decide (i ≥ d) = false := by simpa using hd
        rw [e]
        cases x.testBit i <;> cases x.testBit (i + d) <;> simp
    · have e : decide (i ≥ d) = true := by simpa using hd
      rw [dpi_b mk d i hi hd hi2, hi, hi2, e, Nat.add_sub_cancel' hd]
      cases x.testBit i <;> cases x.testBit (i - d) <;> simp
    · rw [dpi_c mk d i hi hi2, hi]
      by_cases hd : d ≤ i
      · have h3 : mk.testBit (i - d) = false := by
          cases hc : mk.testBit (i - d)
          · rfl
          · exact absurd ⟨hd, hc⟩ hi2
        rw [h3]; simp
      · have e : decide (i ≥ d) = false := by simpa using hd
        rw [e]; simp

theorem BitPerm.and {f : ℕ → ℕ} (hf : BitPerm f) (a b : ℕ) : f (a &&& b) = f a &&& f b := by
  obtain ⟨p, _, _, _, pe⟩ := hf
  apply Nat.eq_of_testBit_eq
  intro i
  rw [pe, Nat.testBit_and, Nat.testBit_and, pe, pe]

theorem BitPerm.or {f : ℕ → ℕ} (hf : BitPerm f) (a b : ℕ) : f (a ||| b) = f a ||| f b := by
  obtain ⟨p, _, _, _, pe⟩ := hf
  apply Nat.eq_of_testBit_eq
  intro i
  rw [pe, Nat.testBit_or, Nat.testBit_or, pe, pe]

theorem BitPerm.xor {f : ℕ → ℕ} (hf : BitPerm f) (a b : ℕ) : f (a ^^^ b) = f a ^^^ f b := by
  obtain ⟨p, _, _, _, pe⟩ := hf
  apply Nat.eq_of_testBit_eq
  intro i
  rw [pe, Nat.testBit_xor, Nat.testBit_xor, pe, pe]

theorem BitPerm.inj {f : ℕ → ℕ} (hf : BitPerm f) {a b : ℕ} (h : f a = f b) : a = b := by
  obtain ⟨p, ps, _, _, pe⟩ := hf
  apply Nat.eq_of_testBit_eq
  intro j
  obtain ⟨i, rfl⟩ := ps j
  rw [← pe, ← pe, h]

theorem BitPerm.zero {f : ℕ → ℕ} (hf : BitPerm f) : f 0 = 0 := by
  obtain ⟨p, _, _, _, pe⟩ := hf
  apply Nat.eq_of_testBit_eq
  intro i
  rw [pe, Nat.zero_testBit, Nat.zero_testBit]

theorem BitPerm.target {f : ℕ → ℕ} (hf : BitPerm f) : f 4095 = 4095 := by
  obtain ⟨p, _, p12, _, pe⟩ := hf
  apply Nat.eq_of_testBit_eq
  intro i
  rw [pe, tb4095, tb4095, decide_eq_decide]
  exact p12 i

theorem tbOnes (i : ℕ) : (16777215 : ℕ).testBit i = decide (i < 24) := by
  have e : (16777215 : ℕ) = 2 ^ 24 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]

theorem BitPerm.ones {f : ℕ → ℕ} (hf : BitPerm f) : f 16777215 = 16777215 := by
  obtain ⟨p, _, _, p24, pe⟩ := hf
  apply Nat.eq_of_testBit_eq
  intro i
  rw [pe, tbOnes, tbOnes, decide_eq_decide]
  exact p24 i

theorem BitPerm.hi {f : ℕ → ℕ} (hf : BitPerm f) : f 16773120 = 16773120 := by
  have e : (16773120 : ℕ) = 16777215 ^^^ 4095 := by decide
  rw [e, hf.xor, hf.ones, hf.target]

theorem lt24_iff (x : ℕ) : x < 16777216 ↔ ∀ i, 24 ≤ i → x.testBit i = false := by
  have e : (16777216 : ℕ) = 2 ^ 24 := by norm_num
  rw [e]
  constructor
  · intro h i hi
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hi))
  · intro h
    exact Nat.lt_pow_two_of_testBit x h

theorem BitPerm.lt {f : ℕ → ℕ} (hf : BitPerm f) (x : ℕ) : f x < 16777216 ↔ x < 16777216 := by
  obtain ⟨p, ps, _, p24, pe⟩ := hf
  rw [lt24_iff, lt24_iff]
  constructor
  · intro h j hj
    obtain ⟨i, rfl⟩ := ps j
    rw [← pe]
    refine h i ?_
    by_contra hc
    have := (p24 i).mpr (not_le.mp hc)
    omega
  · intro h i hi
    rw [pe]
    refine h (p i) ?_
    by_contra hc
    have := (p24 i).mp (not_le.mp hc)
    omega

theorem sub_xor (d : ℕ) (h : d < 16777216) : 16777215 - d = 16777215 ^^^ d := by
  have e : 16777215 - d = 2 ^ 24 - (d + 1) := by omega
  have h' : d < 2 ^ 24 := by omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [e, Nat.testBit_two_pow_sub_succ h', Nat.testBit_xor, tbOnes]
  by_cases hi : i < 24
  · simp [hi]
  · have h3 : d.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h' (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi)))
    simp [hi, h3]

theorem BitPerm.sub {f : ℕ → ℕ} (hf : BitPerm f) (d : ℕ) : f (16777215 - d) = 16777215 - f d := by
  by_cases h : d < 16777216
  · rw [sub_xor d h, sub_xor (f d) ((hf.lt d).mpr h), hf.xor, hf.ones]
  · have h2 : ¬ f d < 16777216 := fun hc => h ((hf.lt d).mp hc)
    have e1 : 16777215 - d = 0 := by omega
    have e2 : 16777215 - f d = 0 := by omega
    rw [e1, e2, hf.zero]

theorem BitPerm.beq {f : ℕ → ℕ} (hf : BitPerm f) (a b : ℕ) : Nat.beq (f a) (f b) = Nat.beq a b := by
  by_cases h : a = b
  · rw [h, Nat.beq_refl, Nat.beq_refl]
  · rw [(beq_false_iff a b).mpr h, (beq_false_iff (f a) (f b)).mpr (fun e => h (hf.inj e))]

theorem BitPerm.beq0 {f : ℕ → ℕ} (hf : BitPerm f) (a : ℕ) : Nat.beq (f a) 0 = Nat.beq a 0 := by
  have := hf.beq a 0
  rwa [hf.zero] at this

theorem BitPerm.domN {f : ℕ → ℕ} (hf : BitPerm f) (w d : ℕ) : domN (f w) (f d) = domN w d := by
  have e1 : Nat.land (Nat.land (f w) 4095) (Nat.sub 16777215 (f d)) =
      f (Nat.land (Nat.land w 4095) (Nat.sub 16777215 d)) := by
    show (f w &&& 4095) &&& (16777215 - f d) = f ((w &&& 4095) &&& (16777215 - d))
    rw [hf.and, hf.and, hf.target, hf.sub]
  have e2 : Nat.land (Nat.land (f d) (Nat.sub 16777215 (f w))) 16773120 =
      f (Nat.land (Nat.land d (Nat.sub 16777215 w)) 16773120) := by
    show (f d &&& (16777215 - f w)) &&& 16773120 = f ((d &&& (16777215 - w)) &&& 16773120)
    rw [hf.and, hf.and, hf.hi, hf.sub]
  unfold _root_.PEqualNP.Outside.L_meta_3420.domN
  rw [e1, e2, hf.beq0, hf.beq0]

theorem BitPerm.blk {f : ℕ → ℕ} (hf : BitPerm f) (m : Bool) (w d : ℕ) :
    blk m (f w) (f d) = blk m w d := by
  cases m
  · exact hf.beq w d
  · exact hf.domN w d

/-- `f` maps `base12` onto itself. -/
def BaseOK (f : ℕ → ℕ) : Prop := ∀ d ∈ base12, ∃ d' ∈ base12, f d' = d

/-- INVARIANCE of reachability under a block-preserving bit permutation that maps `base12`
onto itself (both side conditions: dominance `m = true` and equality `m = false`). -/
theorem Reach.image {f : ℕ → ℕ} (hf : BitPerm f) (hb : BaseOK f) {m : Bool} {D : Finset ℕ} {k : ℕ}
    (h : Reach m D k) : Reach m (D.image f) k := by
  induction h with
  | done k =>
    rw [Finset.image_singleton, hf.target]
    exact Reach.done k
  | step D k u v w ka kb hu hv hw hd hbase _ ih =>
    have hfil : (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))).image f =
        insert (f w) ((D.image f).filter (fun x => (ka = true ∨ x ≠ f u) ∧ (kb = true ∨ x ≠ f v))) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro ⟨x, hx | ⟨hxD, h1, h2⟩, rfl⟩
        · exact Or.inl (by rw [hx])
        · exact Or.inr ⟨⟨x, hxD, rfl⟩, h1.imp_right (fun h e => h (hf.inj e)),
            h2.imp_right (fun h e => h (hf.inj e))⟩
      · rintro (rfl | ⟨⟨x, hxD, rfl⟩, h1, h2⟩)
        · exact ⟨w, Or.inl rfl, rfl⟩
        · exact ⟨x, Or.inr ⟨hxD, h1.imp_right (fun h e => h (by rw [e])),
            h2.imp_right (fun h e => h (by rw [e]))⟩, rfl⟩
    rw [hfil] at ih
    refine Reach.step (D.image f) k (f u) (f v) (f w) ka kb (Finset.mem_image_of_mem f hu)
      (Finset.mem_image_of_mem f hv) ?_ ?_ ?_ ih
    · rcases hw with hw | hw
      · exact Or.inl (by rw [hw, hf.and])
      · exact Or.inr (by rw [hw, hf.or])
    · intro d hdm
      obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hdm
      rw [hf.blk]
      exact hd d' hd'
    · intro d hdm
      obtain ⟨d', hd', rfl⟩ := hb d hdm
      rw [hf.blk]
      exact hbase d' hd'

theorem sig1_perm : BitPerm sig1 := by
  have e : sig1 = fun x => dsw 2 10 (dsw 16384 8 (dsw 65536 7 (dsw 4 6 (dsw 1 5 (dsw 192 3 (dsw 32768 2 x)))))) := by
    funext x; simp only [sig1, letN_eq]
  rw [e]
  exact (dsw_perm 2 10 (by decide) (by decide)).comp ((dsw_perm 16384 8 (by decide) (by decide)).comp
    ((dsw_perm 65536 7 (by decide) (by decide)).comp ((dsw_perm 4 6 (by decide) (by decide)).comp
    ((dsw_perm 1 5 (by decide) (by decide)).comp ((dsw_perm 192 3 (by decide) (by decide)).comp
    (dsw_perm 32768 2 (by decide) (by decide)))))))

theorem sig2_perm : BitPerm sig2 := by
  have e : sig2 = fun x => dsw 12288 8 (dsw 98304 7 (dsw 16416 3 (dsw 1 2 (dsw 584 1 x)))) := by
    funext x; simp only [sig2, letN_eq]
  rw [e]
  exact (dsw_perm 12288 8 (by decide) (by decide)).comp ((dsw_perm 98304 7 (by decide) (by decide)).comp
    ((dsw_perm 16416 3 (by decide) (by decide)).comp ((dsw_perm 1 2 (by decide) (by decide)).comp
    (dsw_perm 584 1 (by decide) (by decide)))))

theorem sig3_perm : BitPerm sig3 := by
  have e : sig3 = fun x => dsw 2 10 (dsw 12289 8 (dsw 131072 5 (dsw 64 4 (dsw 4 3 (dsw 128 2 (dsw 16392 1 x)))))) := by
    funext x; simp only [sig3, letN_eq]
  rw [e]
  exact (dsw_perm 2 10 (by decide) (by decide)).comp ((dsw_perm 12289 8 (by decide) (by decide)).comp
    ((dsw_perm 131072 5 (by decide) (by decide)).comp ((dsw_perm 64 4 (by decide) (by decide)).comp
    ((dsw_perm 4 3 (by decide) (by decide)).comp ((dsw_perm 128 2 (by decide) (by decide)).comp
    (dsw_perm 16392 1 (by decide) (by decide)))))))

theorem sig1_base : BaseOK sig1 := by unfold BaseOK; decide +kernel
theorem sig2_base : BaseOK sig2 := by unfold BaseOK; decide +kernel
theorem sig3_base : BaseOK sig3 := by unfold BaseOK; decide +kernel

-- the checker with symmetric lookup: a child is closed when one of its 3 non-trivial images
-- (as a sorted list) is in the next table.  It enters through the pruning hook, AFTER the
-- plain lookup and the rule `P`, so the images are only computed for children that pass `P`.

def map' (f : ℕ → ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun a _ ih => f a :: ih) l

theorem map'_eq (f : ℕ → ℕ) (l : List ℕ) : map' f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => show f a :: map' f l = _; rw [ih]; rfl

def sort' (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun a _ ih => ins' a ih) l

theorem sort'_perm (l : List ℕ) : (sort' l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih =>
    show (ins' a (sort' l)).Perm (a :: l)
    rw [ins'_eq]
    exact (ins_perm a _).trans (List.Perm.cons a ih)

/-- the sorted image of `l` under `f` is in the table. -/
noncomputable def symHas1 (f : ℕ → ℕ) (prev : Tree) (l : List ℕ) : Bool :=
  forceL (map' f l) (fun l1 => forceL (sort' l1) (has' prev))

theorem symHas1_sound {m : Bool} {f : ℕ → ℕ} {prev : Tree} {k : ℕ} {l : List ℕ} (hf : BitPerm f)
    (hb : BaseOK f) (hinv : Inv m prev k) (h : symHas1 f prev l = true) : ¬ Reach m l.toFinset k := by
  intro hR
  unfold symHas1 at h
  rw [forceL_eq, forceL_eq, has'_eq, map'_eq] at h
  have h2 := hinv _ h
  have e : (sort' (l.map f)).toFinset = l.toFinset.image f := by
    rw [List.toFinset_eq_of_perm _ _ (sort'_perm _)]
    ext y
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
  rw [e] at h2
  exact h2 (hR.image hf hb)

noncomputable def symHas (prev : Tree) (l : List ℕ) : Bool :=
  bor (symHas1 sig1 prev l) (bor (symHas1 sig2 prev l) (symHas1 sig3 prev l))

theorem symHas_sound {m : Bool} {prev : Tree} {k : ℕ} {l : List ℕ}
    (hinv : Inv m prev k) (h : symHas prev l = true) : ¬ Reach m l.toFinset k := by
  unfold symHas at h
  rw [bor_eq, bor_eq] at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h | h
  · exact symHas1_sound sig1_perm sig1_base hinv h
  · exact symHas1_sound sig2_perm sig2_base hinv h
  · exact symHas1_sound sig3_perm sig3_base hinv h

/-- pruning rule `P` extended by the symmetric lookup in the table `prev` of level `k0`. -/
noncomputable def symP (P : List ℕ → ℕ → Bool) (prev : Tree) (k0 : ℕ) (l : List ℕ) (k : ℕ) : Bool :=
  band (P l k) (bnot (band (Nat.beq k k0) (symHas prev l)))

theorem symP_ok {m : Bool} {P : List ℕ → ℕ → Bool} {prev : Tree} {k0 : ℕ}
    (hP : PruneOK m P) (hinv : Inv m prev k0) : PruneOK m (symP P prev k0) := by
  intro l k hnd hR
  unfold symP
  rw [band_eq, bnot_eq, band_eq, hP l k hnd hR]
  cases hk : Nat.beq k k0
  · rfl
  · have e : k = k0 := Nat.eq_of_beq_eq_true hk
    subst e
    cases hs : symHas prev l
    · rfl
    · exact absurd hR (symHas_sound hinv hs)

/-- one level of the symmetry-reduced table. -/
theorem level_sym {m : Bool} {P : List ℕ → ℕ → Bool} {prev T : Tree} {k : ℕ}
    (hP : PruneOK m P) (hinv : Inv m prev k)
    (h : tall (expFast m (symP P prev k) prev k) T = true) : Inv m T (k + 1) :=
  level_fast (symP_ok hP hinv) hinv h

/-- start states: closed directly or through a symmetric image. -/
noncomputable def closedS (prev : Tree) (k : ℕ) (l : List ℕ) : Bool :=
  bor (closed prev k l) (symHas prev l)

theorem start_sym {m : Bool} {prev : Tree} {n : ℕ} (hinv : Inv m prev n)
    (h : subsAll base10 (closedS prev n) = true) : NoStart m n := by
  intro L hL
  have hs : (base10.filter (fun x => decide (x ∈ L))).Sublist base10 := List.filter_sublist
  have he : (base10.filter (fun x => decide (x ∈ L))).toFinset = L := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hL x h, h⟩⟩
  have hnd : (base10.filter (fun x => decide (x ∈ L))).Nodup := List.Nodup.sublist hs (by decide)
  have h2 := subsAll_sub base10 _ h _ hs
  unfold closedS at h2
  rw [bor_eq, Bool.or_eq_true] at h2
  rw [← he]
  rcases h2 with h2 | h2
  · exact closed_sound hnd hinv h2
  · exact symHas_sound hinv h2
