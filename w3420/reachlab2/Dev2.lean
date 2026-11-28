import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_3420

-- Words are naturals below 2^24.  Bits 0..11 are edge rows, bits 12..23 independent rows.

/-- dominance test: `d` has every edge bit of `w` and no independent bit outside `w`. -/
def domN (w d : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.land w 4095) (Nat.sub 16777215 d)) 0 &&
  Nat.beq (Nat.land (Nat.land d (Nat.sub 16777215 w)) 16773120) 0

/-- the blocking relation: dominance (`m = true`) or plain equality (`m = false`). -/
def blk (m : Bool) (w d : ℕ) : Bool := cond m (domN w d) (Nat.beq w d)

def base10 : List ℕ :=
  [113184, 430348, 902208, 3227782, 5521457, 5689661, 8532035, 11083800, 13501056, 15731968]

def base12 : List ℕ := 0 :: 16777215 :: base10

theorem land_compl (w : ℕ) : w &&& (16777215 - w) = 0 := by
  rcases lt_or_ge w (2 ^ 24) with h | h
  · apply Nat.eq_of_testBit_eq
    intro i
    have e : 16777215 - w = 2 ^ 24 - (w + 1) := by omega
    rw [e, Nat.testBit_and, Nat.testBit_two_pow_sub_succ h]
    cases w.testBit i <;> simp
  · have e : 16777215 - w = 0 := by omega
    simp [e]

theorem domN_refl (w : ℕ) : domN w w = true := by
  have h := land_compl w
  have h1 : Nat.land (Nat.land w 4095) (Nat.sub 16777215 w) = 0 := by
    show (w &&& 4095) &&& (16777215 - w) = 0
    rw [Nat.and_right_comm, h]; simp
  have h2 : Nat.land (Nat.land w (Nat.sub 16777215 w)) 16773120 = 0 := by
    show (w &&& (16777215 - w)) &&& 16773120 = 0
    rw [h]; simp
  unfold domN
  rw [h1, h2]
  rfl

theorem blk_refl (m : Bool) (w : ℕ) : blk m w w = true := by
  cases m
  · simp [blk]
  · simp [blk, domN_refl]

/-- abstract reachability of the final live set `{4095}` from live set `D` within `k` steps. -/
inductive Reach (m : Bool) : Finset ℕ → ℕ → Prop
  | done (k : ℕ) : Reach m {4095} k
  | step (D : Finset ℕ) (k u v w : ℕ) (ka kb : Bool) :
      u ∈ D → v ∈ D → (w = u &&& v ∨ w = u ||| v) →
      (∀ d ∈ D, blk m w d = false) → (∀ d ∈ base12, blk m w d = false) →
      Reach m (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k →
      Reach m D (k + 1)

theorem Reach.mono {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) : Reach m D (k + 1) := by
  induction h with
  | done k => exact Reach.done _
  | step D k u v w ka kb hu hv hw hd hb _ ih => exact Reach.step D (k + 1) u v w ka kb hu hv hw hd hb ih

theorem Reach.mono_le {m : Bool} {D : Finset ℕ} {k k' : ℕ} (hk : k ≤ k') (h : Reach m D k) :
    Reach m D k' := by
  induction hk with
  | refl => exact h
  | step _ ih => exact ih.mono

theorem Reach.zero {m : Bool} {D : Finset ℕ} (h : Reach m D 0) : D = {4095} := by
  cases h
  rfl

theorem Reach.inv' {m : Bool} {D : Finset ℕ} {k' : ℕ} (h : Reach m D k') : ∀ k : ℕ, k' = k + 1 →
    D = {4095} ∨ ∃ (u v w : ℕ) (ka kb : Bool), u ∈ D ∧ v ∈ D ∧ (w = u &&& v ∨ w = u ||| v) ∧
      (∀ d ∈ D, blk m w d = false) ∧ (∀ d ∈ base12, blk m w d = false) ∧
      Reach m (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k := by
  induction h with
  | done k0 => intro _ _; exact Or.inl rfl
  | step D k0 u v w ka kb hu hv hw hd hb hr _ =>
    intro k hk
    obtain rfl : k0 = k := by omega
    exact Or.inr ⟨u, v, w, ka, kb, hu, hv, hw, hd, hb, hr⟩

theorem Reach.inv {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D (k + 1)) :
    D = {4095} ∨ ∃ (u v w : ℕ) (ka kb : Bool), u ∈ D ∧ v ∈ D ∧ (w = u &&& v ∨ w = u ||| v) ∧
      (∀ d ∈ D, blk m w d = false) ∧ (∀ d ∈ base12, blk m w d = false) ∧
      Reach m (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k :=
  h.inv' k rfl

theorem Reach.card {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) : D.card ≤ k + 1 := by
  induction h with
  | done k => simp
  | step D k u v w ka kb hu hv hw hd hb _ ih =>
    have hwD : w ∉ D := fun hm => by
      have := hd w hm
      rw [blk_refl] at this
      exact Bool.noConfusion this
    have hwF : w ∉ D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)) :=
      fun hm => hwD (Finset.mem_of_mem_filter _ hm)
    rw [Finset.card_insert_of_notMem hwF] at ih
    have hsub : D ⊆ insert u (insert v
        (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) := by
      intro x hx
      by_cases h1 : x = u
      · simp [h1]
      by_cases h2 : x = v
      · simp [h2]
      simp [hx, h1, h2]
    have h2 := Finset.card_le_card hsub
    have h3 := Finset.card_insert_le u (insert v
        (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))))
    have h4 := Finset.card_insert_le v
        (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))
    omega

theorem tb4095 (i : ℕ) : (4095 : ℕ).testBit i = decide (i < 12) := by
  have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]

theorem Reach.sep {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) (e i : ℕ) (he : e < 12)
    (hi : 12 ≤ i) : ∃ w ∈ D, w.testBit e = true ∧ w.testBit i = false := by
  induction h with
  | done k =>
    refine ⟨4095, by simp, ?_, ?_⟩
    · rw [tb4095]; simpa using he
    · rw [tb4095]; simpa using hi
  | step D k u v w ka kb hu hv hw hd hb _ ih =>
    obtain ⟨x, hx, h1, h2⟩ := ih
    rcases Finset.mem_insert.mp hx with hxw | hx
    · subst hxw
      rcases hw with hw | hw
      · subst hw
        rw [Nat.testBit_and] at h1 h2
        cases hum : u.testBit i
        · exact ⟨u, hu, by simp_all, hum⟩
        · exact ⟨v, hv, by simp_all, by simp_all⟩
      · subst hw
        rw [Nat.testBit_or] at h1 h2
        cases hue : u.testBit e
        · exact ⟨v, hv, by simp_all, by simp_all⟩
        · exact ⟨u, hu, hue, by simp_all⟩
    · exact ⟨x, Finset.mem_of_mem_filter _ hx, h1, h2⟩

-- the computable checker

def tb (w e : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb_eq (w e : ℕ) : tb w e = w.testBit e := by
  have h : Nat.land (Nat.shiftRight w e) 1 = 1 &&& (w >>> e) := Nat.and_comm _ _
  unfold tb Nat.testBit
  rw [h]
  generalize (1 &&& w >>> e) = X
  cases X <;> rfl

/-- the rectangle of `x`: bit `12 * e + i` is set when `x` has edge bit `e` and lacks
independent bit `12 + i`. -/
def rect (x J : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)

def rectW (x : ℕ) : ℕ := rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12

theorem rect_tb (x J i : ℕ) (hJ : J.testBit i = true) : ∀ n e : ℕ, e < n → x.testBit e = true →
    (rect x J n).testBit (12 * e + i) = true := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he hx
    show ((cond (tb x n) (J <<< (12 * n)) 0) ||| rect x J n).testBit (12 * e + i) = true
    rw [Nat.testBit_or]
    by_cases hen : e = n
    · subst hen
      rw [tb_eq, hx]
      simp [Nat.testBit_shiftLeft, hJ]
    · rw [ih e (by omega) hx]
      simp

theorem rectW_tb (x e i : ℕ) (he : e < 12) (hi : i < 12) (h1 : x.testBit e = true)
    (h2 : x.testBit (12 + i) = false) : (rectW x).testBit (12 * e + i) = true := by
  apply rect_tb _ _ _ _ 12 e he h1
  show ((x >>> 12) ^^^ 4095).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]
  simp [hi]

theorem sep_bit {m : Bool} {D : Finset ℕ} {k : ℕ} (hR : Reach m D k) (p : ℕ) (hp : p < 144) :
    ∃ x ∈ D, (rectW x).testBit p = true := by
  obtain ⟨x, hx, h1, h2⟩ := hR.sep (p / 12) (12 + p % 12) (by omega) (by omega)
  refine ⟨x, hx, ?_⟩
  have := rectW_tb x (p / 12) (p % 12) (by omega) (Nat.mod_lt _ (by norm_num)) h1 h2
  rwa [Nat.div_add_mod] at this

def full : ℕ := 22300745198530623141535718272648361505980415

theorem full_eq : full = 2 ^ 144 - 1 := by norm_num [full]

/-- cover test on the union `c` of rectangles. -/
def covR (c : ℕ) : Bool := Nat.beq (Nat.land c full) full

theorem covR_of (c : ℕ) (h : ∀ p, p < 144 → c.testBit p = true) : covR c = true := by
  have e : Nat.land c full = full := by
    show c &&& full = full
    rw [full_eq]
    apply Nat.eq_of_testBit_eq
    intro p
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    by_cases hp : p < 144
    · simp [hp, h p hp]
    · simp [hp]
  unfold covR
  rw [e]
  exact Nat.beq_refl _

def orR : List ℕ → ℕ
  | [] => 0
  | x :: l => Nat.lor (rectW x) (orR l)

theorem orR_tb (p : ℕ) : ∀ l : List ℕ, ∀ x ∈ l, (rectW x).testBit p = true →
    (orR l).testBit p = true := by
  intro l
  induction l with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
    intro x hx h
    show (rectW a ||| orR l).testBit p = true
    rw [Nat.testBit_or]
    rcases List.mem_cons.mp hx with hxa | hx
    · rw [← hxa, h]; rfl
    · rw [ih x hx h]; simp

theorem cover_sound {m : Bool} {l : List ℕ} {k : ℕ} (h : covR (orR l) = false) :
    ¬ Reach m l.toFinset k := by
  intro hR
  have : covR (orR l) = true := by
    apply covR_of
    intro p hp
    obtain ⟨x, hx, hb⟩ := sep_bit hR p hp
    exact orR_tb p l x (List.mem_toFinset.mp hx) hb
  rw [h] at this
  exact Bool.noConfusion this

def allFinal : List ℕ → Bool
  | [] => true
  | a :: l => Nat.beq a 4095 && allFinal l

theorem allFinal_of : ∀ l : List ℕ, (∀ a ∈ l, a = 4095) → allFinal l = true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    have ha := h a (List.mem_cons_self)
    simp only [allFinal, ha, Bool.and_eq_true]
    exact ⟨rfl, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))⟩

theorem notFinal {l : List ℕ} (h : allFinal l = false) : l.toFinset ≠ {4095} := by
  intro he
  have : allFinal l = true := by
    apply allFinal_of
    intro a ha
    have : a ∈ l.toFinset := List.mem_toFinset.mpr ha
    rw [he] at this
    exact Finset.mem_singleton.mp this
  rw [h] at this
  exact Bool.noConfusion this

def PruneOK (m : Bool) (P : List ℕ → ℕ → Bool) : Prop :=
  ∀ (l : List ℕ) (k : ℕ), l.Nodup → Reach m l.toFinset k → P l k = true

-- ===== rectangle test for tight states (Karchmer-Wigderson partition of a read-once formula) =====

theorem ite_p {c : Prop} [Decidable c] (a b : ℕ) (h : c) : (if c then a else b) = a := by
  split
  · rfl
  · contradiction

theorem ite_n {c : Prop} [Decidable c] (a b : ℕ) (h : ¬ c) : (if c then a else b) = b := by
  split
  · contradiction
  · rfl

theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hs _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab

/-- one backward step of the Karchmer-Wigderson partition: the cells owned by the gate `w` are
handed to its two inputs `u`, `v` according to `c`. -/
theorem kw_step (D D' : Finset ℕ) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, e < 12 → 12 ≤ i →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', e < 12 → e' < 12 → 12 ≤ i → 12 ≤ i' → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, e < 12 → 12 ≤ i →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', e < 12 → e' < 12 → 12 ≤ i → 12 ≤ i' → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, e < 12 → 12 ≤ i → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_p _ _ (h)]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2, h3⟩ := hf e i he hi
    show (if f e i = w then (cond (c e i) u v) else f e i) ∈ D ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit e = true ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit i = false
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i he hi hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i h2 h3 hcc⟩
    · rw [ite_n _ _ (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
  · intro e i e' i' he he' hi hi' heq
    show (if f e i' = w then (cond (c e i') u v) else f e i') =
      (if f e i = w then (cond (c e i) u v) else f e i)
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
      (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i he hi h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' he' hi' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_p _ _ (h3), ite_p _ _ (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_n _ _ (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_n _ _ (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_n _ _ h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_n _ _ h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_n _ _ (h3n)]
        exact h3

theorem size_lb2 (D : Finset ℕ) (u v : ℕ) (ka kb : Bool) :
    D.card ≤ (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))).card +
      (cond ka 0 1 + cond kb 0 1) := by
  have hsub : D ⊆ (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) ∪
      ((cond ka ∅ {u}) ∪ (cond kb ∅ {v})) := by
    intro x hx
    by_cases h1 : x = u <;> by_cases h2 : x = v <;> cases ka <;> cases kb <;> simp_all
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))
    ((cond ka ∅ {u}) ∪ (cond kb ∅ {v}))
  have h3 := Finset.card_union_le (cond ka (∅ : Finset ℕ) {u}) (cond kb ∅ {v})
  have h4 : (cond ka (∅ : Finset ℕ) {u}).card = cond ka 0 1 := by cases ka <;> simp
  have h5 : (cond kb (∅ : Finset ℕ) {v}).card = cond kb 0 1 := by cases kb <;> simp
  omega

theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

/-- **Karchmer-Wigderson partition.**  In a tight state (`|D| = k + 1`: every live word is read
exactly once, the rest of the computation is a read-once formula over `D`) every grid cell
(edge row `e < 12`, independent row `i ≥ 12`) has an owner `f e i ∈ D` with `e ∈ E(owner)`,
`i ∉ I(owner)`, and the cells of one owner form a combinatorial rectangle. -/
theorem Reach.kw {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) (ht : D.card = k + 1) :
    ∃ f : ℕ → ℕ → ℕ,
      (∀ e i, e < 12 → 12 ≤ i →
        f e i ∈ D ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
      (∀ e i e' i', e < 12 → e' < 12 → 12 ≤ i → 12 ≤ i' → f e i = f e' i' → f e i' = f e i) := by
  induction h with
  | done k =>
    refine ⟨fun _ _ => 4095, ?_, ?_⟩
    · intro e i he hi
      refine ⟨by simp, ?_, ?_⟩
      · rw [tb4095]; simpa using he
      · rw [tb4095]; simpa using hi
    · intros; rfl
  | step D k u v w ka kb hu hv hw hd hb hR ih =>
    have hwD : w ∉ D := fun hm => by
      have := hd w hm
      rw [blk_refl] at this
      exact Bool.noConfusion this
    have hwu : w ≠ u := fun h => hwD (h ▸ hu)
    have hwv : w ≠ v := fun h => hwD (h ▸ hv)
    have huv : u ≠ v := by
      rintro rfl
      rcases hw with hw | hw
      · rw [Nat.and_self] at hw; exact hwu hw
      · rw [Nat.or_self] at hw; exact hwu hw
    have hwF : w ∉ D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)) :=
      fun hm => hwD (Finset.mem_of_mem_filter _ hm)
    have hkk : ka = false ∧ kb = false := by
      have h1 := hR.card
      rw [Finset.card_insert_of_notMem hwF] at h1
      have h2 := size_lb2 D u v ka kb
      generalize (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))).card = c at h1 h2
      cases ka <;> cases kb
      · exact ⟨rfl, rfl⟩
      · exfalso
        have h2' : D.card ≤ c + (1 + 0) := h2
        omega
      · exfalso
        have h2' : D.card ≤ c + (0 + 1) := h2
        omega
      · exfalso
        have h2' : D.card ≤ c + (0 + 0) := h2
        omega
    obtain ⟨rfl, rfl⟩ := hkk
    have h1 := hR.card
    rw [Finset.card_insert_of_notMem hwF] at h1
    have h2 : D.card ≤ (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))).card + (1 + 1) :=
      size_lb2 D u v false false
    have hc : (insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v)))).card = k + 1 := by
      rw [Finset.card_insert_of_notMem hwF]; omega
    obtain ⟨f, hf, hr⟩ := ih hc
    have huD : u ∉ insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact hwu h.symm
      · have := (Finset.mem_filter.mp h).2.1
        simp at this
    have hvD : v ∉ insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))) := by
      intro hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact hwv h.symm
      · have := (Finset.mem_filter.mp h).2.2
        simp at this
    have hsub : ∀ x ∈ insert w (D.filter
        (fun x => (false = true ∨ x ≠ u) ∧ (false = true ∨ x ≠ v))), x ≠ w → x ∈ D := by
      intro x hx hxw
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxw
      · exact Finset.mem_of_mem_filter _ h
    rcases hw with rfl | rfl
    · exact kw_step D _ u v (u &&& v) (fun _ i => !(u.testBit i)) f hu hv huv huD hvD hsub hf hr
        (fun e i h1 h2 h3 => and_cu u v e i h1 h2 h3) (fun e i h1 h2 h3 => and_cv u v e i h1 h2 h3)
        (fun e i e' i' h => h.symm)
    · exact kw_step D _ u v (u ||| v) (fun e _ => u.testBit e) f hu hv huv huD hvD hsub hf hr
        (fun e i h1 h2 h3 => or_cu u v e i h1 h2 h3) (fun e i h1 h2 h3 => or_cv u v e i h1 h2 h3)
        (fun e i e' i' _ => rfl)

-- bit lemmas for the raw operations

theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q

theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q

theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q

theorem full_tb (q : ℕ) : full.testBit q = decide (q < 144) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]

theorem land_sub (h a : ℕ) (H : ∀ q, h.testBit q = true → a.testBit q = true) :
    Nat.land h a = h := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land]
  cases hh : h.testBit q
  · rfl
  · rw [H q hh]; rfl

theorem land_disj (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.land a h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, Nat.zero_testBit]
  cases ha : a.testBit q
  · rfl
  · cases hh : h.testBit q
    · rfl
    · exact (H q ha hh).elim

-- the rectangular hull of a 144-bit cell set, by shifts and masks only

def orS (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x s)

def orSL (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x s)

theorem orS_tb (x s q : ℕ) : (orS x s).testBit q = (x.testBit q || x.testBit (s + q)) := by
  show (x ||| x >>> s).testBit q = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]

theorem orSL_tb (x s q : ℕ) :
    (orSL x s).testBit q = (x.testBit q || (decide (s ≤ q) && x.testBit (q - s))) := by
  show (x ||| x <<< s).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]

theorem orS_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ p.testBit (k * j + q) = true) (q : ℕ)
    (h : (orS x (k * s)).testBit q = true) : ∃ j, j < n + s ∧ p.testBit (k * j + q) = true := by
  rw [orS_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hp⟩ := hx q h
    exact ⟨j, by omega, hp⟩
  · obtain ⟨j, hj, hp⟩ := hx _ h
    refine ⟨j + s, by omega, ?_⟩
    rw [Nat.mul_add, Nat.add_assoc]; exact hp

theorem orSL_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true)
    (q : ℕ) (h : (orSL x (k * s)).testBit q = true) :
    ∃ j, j < n + s ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hs, h⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx q h
    exact ⟨j, by omega, hq, hp⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx _ h
    have e : q - k * (j + s) = q - k * s - k * j := by rw [Nat.mul_add]; omega
    refine ⟨j + s, by omega, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [e]; exact hp

/-- bit `12 * e` for every row `e < 12`. -/
def rowM : ℕ := 5445847423328601499764522166702896582657

theorem rowM_tb (q : ℕ) (h : rowM.testBit q = true) : q < 144 ∧ q % 12 = 0 := by
  have hlt : q < 144 := by
    by_contra hq
    have h0 : rowM.testBit q = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : rowM < 2 ^ 144 := by norm_num [rowM]
      have h2 : (2 : ℕ) ^ 144 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0] at h
    exact Bool.noConfusion h
  have hall : ∀ q : ℕ, q < 144 → rowM.testBit q = true → q % 12 = 0 := by decide +kernel
  exact ⟨hlt, hall q hlt h⟩

/-- bit `12 * e` is set when row `e` of `p` is not empty. -/
def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM

/-- the union of the rows of `p` (12 bits). -/
def colsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095

def hullC (p : ℕ) : ℕ :=
  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
    (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)

/-- rectangular hull (rows of `p` times columns of `p`) of the cells of `p` below 144. -/
def hull (p : ℕ) : ℕ := hullC (Nat.land p full)

theorem rowsOf_tb (p q : ℕ) (h : (rowsOf p).testBit q = true) :
    (q < 144 ∧ q % 12 = 0) ∧ ∃ j, j < 12 ∧ p.testBit (j + q) = true := by
  unfold rowsOf at h
  rw [tb_land, Bool.and_eq_true] at h
  refine ⟨rowM_tb q h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (1 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 1 p _ 1 6 h0
  have h2 := orS_ex 1 p _ _ 3 h1
  have h3 := orS_ex 1 p _ _ 1 h2
  have h4 := orS_ex 1 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, by simpa using hp⟩

theorem colsOf_tb (p q : ℕ) (h : (colsOf p).testBit q = true) :
    q < 12 ∧ ∃ j, j < 16 ∧ p.testBit (12 * j + q) = true := by
  unfold colsOf at h
  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (12 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 12 p _ 1 8 h0
  have h2 := orS_ex 12 p _ _ 4 h1
  have h3 := orS_ex 12 p _ _ 2 h2
  have h4 := orS_ex 12 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, hp⟩

theorem hullC_spec (p : ℕ) (hp : ∀ q, p.testBit q = true → q < 144) (q : ℕ)
    (h : (hullC p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  unfold hullC at h
  rw [tb_land, Bool.and_eq_true] at h
  obtain ⟨hR, hC⟩ := h
  have r0 : ∀ q, (rowsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 1 * j ≤ q ∧ (rowsOf p).testBit (q - 1 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have r1 := orSL_ex 1 (rowsOf p) _ 1 6 r0
  have r2 := orSL_ex 1 (rowsOf p) _ _ 3 r1
  have r3 := orSL_ex 1 (rowsOf p) _ _ 1 r2
  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3
  obtain ⟨j, hj, hjq, hr⟩ := r4 q hR
  obtain ⟨⟨hb, hm⟩, i, hi, hpi⟩ := rowsOf_tb p _ hr
  have c0 : ∀ q, (colsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 12 * j ≤ q ∧ (colsOf p).testBit (q - 12 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have c1 := orSL_ex 12 (colsOf p) _ 1 8 c0
  have c2 := orSL_ex 12 (colsOf p) _ _ 4 c1
  have c3 := orSL_ex 12 (colsOf p) _ _ 2 c2
  have c4 := orSL_ex 12 (colsOf p) _ _ 1 c3
  obtain ⟨j', hj', hjq', hc⟩ := c4 q hC
  obtain ⟨hlt, e', he', hpe⟩ := colsOf_tb p _ hc
  have e1 : i + (q - 1 * j) = 12 * (q / 12) + i := by omega
  have e2 : q - 12 * j' = q % 12 := by omega
  rw [e1] at hpi
  rw [e2] at hpe
  have hb' := hp _ hpe
  exact ⟨by omega, i, e', hi, by omega, hpi, hpe⟩

theorem hull_spec (p q : ℕ) (h : (hull p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  have hp : ∀ q, (Nat.land p full).testBit q = true → q < 144 := by
    intro q hq
    rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  obtain ⟨h1, i, e', hi, he, ha, hb⟩ := hullC_spec _ hp q h
  rw [tb_land, Bool.and_eq_true] at ha hb
  exact ⟨h1, i, e', hi, he, ha.1, hb.1⟩

-- the test on the list of available cell sets (one 144-bit mask per live word)

/-- cells lying in at least two of the masks (`o`: union so far, `t`: result so far). -/
def tw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))

/-- hull of the private cells of `a` (`t`: the cells covered at least twice). -/
def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t full))

/-- every private hull lies inside its own mask and the hulls are pairwise disjoint. -/
def hullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
      (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a)))

/-- one propagation round. -/
def avOK1 (as : List ℕ) : Bool := hullsOK (tw as 0 0) as 0

def orL : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.lor a (orL l)

/-- remove the other words' private hulls (`nO`: complement of the union of all hulls). -/
def upd (t nO a : ℕ) : ℕ := Nat.lor (Nat.land a nO) (priv t a)

def nextAv (as : List ℕ) : List ℕ :=
  as.map (upd (tw as 0 0) (Nat.xor (orL (as.map (priv (tw as 0 0)))) full))

/-- `n` propagation rounds, with a cover test after every removal. -/
def avOK : ℕ → List ℕ → Bool
  | 0, _ => true
  | n + 1, as => avOK1 as && (covR (orL (nextAv as)) && avOK n (nextAv as))

/-- one-round rectangle test of a state. -/
def rectOK1 (l : List ℕ) : Bool := avOK1 (l.map rectW)

/-- `n`-round rectangle test of a state. -/
def rectOK (n : ℕ) (l : List ℕ) : Bool := avOK n (l.map rectW)

def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')

/-- a partition of the 144 cells into rectangles, one inside each mask. -/
structure Part (zs : List ((ℕ → Prop) × ℕ)) : Prop where
  rect : ∀ z ∈ zs, IsRect z.1
  bnd : ∀ z ∈ zs, ∀ q, z.1 q → q < 144
  disj : zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)
  cov : ∀ q, q < 144 → ∃ z ∈ zs, z.1 q
  sub : ∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true

theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2

theorem priv_in {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) : ∀ z ∈ zs, ∀ q,
    (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q = true → z.1 q := by
  intro z hz q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x = true → z.1 x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (zs.map Prod.snd) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z', hz', hzq⟩ := hP.cov x hx
    by_cases hzz : z' = z
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) zs hpw z' hz' z hz hzz
        ⟨hP.sub z' hz' x hzq, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hP.rect z hz (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

theorem hullsOK_sound (t : ℕ) : ∀ (zs : List ((ℕ → Prop) × ℕ)) (acc : ℕ),
    (∀ z ∈ zs, ∀ q, (priv t z.2).testBit q = true → z.1 q) →
    (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true) →
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) →
    (∀ q, acc.testBit q = true → ∀ z ∈ zs, ¬ z.1 q) →
    hullsOK t (zs.map Prod.snd) acc = true := by
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro acc hh hs hd ha
    rw [List.pairwise_cons] at hd
    have hz := hh z List.mem_cons_self
    have e1 := land_sub _ _ (fun q hq => hs z List.mem_cons_self q (hz q hq))
    have e2 := land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z List.mem_cons_self (hz q h2))
    have e3 := ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (List.mem_cons_of_mem _ hz'))
      (fun z' hz' => hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q => by
        rw [tb_lor, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
        · exact hd.1 z' hz' q (hz q hq) hz'q)
    show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
      (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
        hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2)))) = true
    rw [e1, e2, e3, Nat.beq_refl]
    rfl

theorem avOK1_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1 (zs.map Prod.snd) = true :=
  hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)

theorem orL_tb (q : ℕ) : ∀ as : List ℕ, (orL as).testBit q = true →
    ∃ a ∈ as, a.testBit q = true := by
  intro as
  induction as with
  | nil => intro h; simp [orL] at h
  | cons a l ih =>
    intro h
    have h' : (Nat.lor a (orL l)).testBit q = true := h
    rw [tb_lor, Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · exact ⟨a, List.mem_cons_self, h'⟩
    · obtain ⟨b, hb, hbq⟩ := ih h'
      exact ⟨b, List.mem_cons_of_mem _ hb, hbq⟩

theorem orL_tb' (q : ℕ) : ∀ as : List ℕ, ∀ a ∈ as, a.testBit q = true →
    (orL as).testBit q = true := by
  intro as
  induction as with
  | nil => intro a ha; simp at ha
  | cons b l ih =>
    intro a ha h
    show (Nat.lor b (orL l)).testBit q = true
    rw [tb_lor]
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [h]; rfl
    · rw [ih a ha h]; simp

/-- the partition survives a propagation round. -/
theorem Part.next {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    ∃ zs' : List ((ℕ → Prop) × ℕ), zs'.map Prod.snd = nextAv (zs.map Prod.snd) ∧ Part zs' := by
  refine ⟨zs.map (fun z => (z.1, upd (tw (zs.map Prod.snd) 0 0)
    (Nat.xor (orL ((zs.map Prod.snd).map (priv (tw (zs.map Prod.snd) 0 0)))) full) z.2)), ?_, ?_⟩
  · unfold nextAv
    simp only [List.map_map]
    rfl
  · constructor
    · intro z hz
      obtain ⟨z0, hz0, rfl⟩ := List.mem_map.mp hz
      exact hP.rect z0 hz0
    · intro z hz
      obtain ⟨z0, hz0, rfl⟩ := List.mem_map.mp hz
      exact hP.bnd z0 hz0
    · rw [List.pairwise_map]
      exact hP.disj
    · intro q hq
      obtain ⟨z, hz, hzq⟩ := hP.cov q hq
      exact ⟨_, List.mem_map.mpr ⟨z, hz, rfl⟩, hzq⟩
    · intro z hz q hzq
      obtain ⟨z0, hz0, rfl⟩ := List.mem_map.mp hz
      have hzq0 : z0.1 q := hzq
      show (upd (tw (zs.map Prod.snd) 0 0)
        (Nat.xor (orL ((zs.map Prod.snd).map (priv (tw (zs.map Prod.snd) 0 0)))) full)
        z0.2).testBit q = true
      unfold upd
      rw [tb_lor, tb_land, tb_xor, full_tb, hP.sub z0 hz0 q hzq0]
      have hq := hP.bnd z0 hz0 q hzq0
      cases hO : (orL ((zs.map Prod.snd).map (priv (tw (zs.map Prod.snd) 0 0)))).testBit q
      · simp [hq]
      · obtain ⟨a, ha, haq⟩ := orL_tb q _ hO
        rw [List.map_map] at ha
        obtain ⟨z1, hz1, rfl⟩ := List.mem_map.mp ha
        have h1 : z1.1 q := priv_in hP z1 hz1 q haq
        have hzz : z1 = z0 := by
          by_contra hne
          exact pw_forall (fun a b h q h1 h2 => h q h2 h1) zs hP.disj z1 hz1 z0 hz0 hne q h1 hzq0
        rw [hzz] at haq
        have haq' : (priv (tw (zs.map Prod.snd) 0 0) z0.2).testBit q = true := haq
        rw [haq']
        simp

theorem Part.covR {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    covR (orL (zs.map Prod.snd)) = true := by
  apply covR_of
  intro q hq
  obtain ⟨z, hz, hzq⟩ := hP.cov q hq
  exact orL_tb' q _ z.2 (List.mem_map.mpr ⟨z, hz, rfl⟩) (hP.sub z hz q hzq)

theorem avOK_sound : ∀ (n : ℕ) (zs : List ((ℕ → Prop) × ℕ)), Part zs →
    avOK n (zs.map Prod.snd) = true := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro zs hP
    obtain ⟨zs', he, hP'⟩ := hP.next
    show (avOK1 (zs.map Prod.snd) && (covR (orL (nextAv (zs.map Prod.snd))) &&
      avOK n (nextAv (zs.map Prod.snd)))) = true
    rw [avOK1_sound hP, ← he, ih zs' hP', hP'.covR]
    rfl

/-- a tight reachable state has a rectangle partition inside the rectangles of its words. -/
theorem part_of_reach {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hlen : l.length = k + 1)
    (hR : Reach m l.toFinset k) :
    ∃ zs : List ((ℕ → Prop) × ℕ), zs.map Prod.snd = l.map rectW ∧ Part zs := by
  have hc : l.toFinset.card = k + 1 := by rw [List.toFinset_card_of_nodup hnd, hlen]
  obtain ⟨f, hf, hr⟩ := hR.kw hc
  refine ⟨l.map (fun w => ((fun q => q < 144 ∧ f (q / 12) (12 + q % 12) = w), rectW w)), ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · constructor
    · intro z hz
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      intro e i e' i' he hi he' hi' h1 h2
      have h1' : f ((12 * e + i) / 12) (12 + (12 * e + i) % 12) = w := h1.2
      have h2' : f ((12 * e' + i') / 12) (12 + (12 * e' + i') % 12) = w := h2.2
      have e1 : (12 * e + i) / 12 = e := by omega
      have e2 : (12 * e + i) % 12 = i := by omega
      have e3 : (12 * e' + i') / 12 = e' := by omega
      have e4 : (12 * e' + i') % 12 = i' := by omega
      have e5 : (12 * e + i') / 12 = e := by omega
      have e6 : (12 * e + i') % 12 = i' := by omega
      rw [e1, e2] at h1'
      rw [e3, e4] at h2'
      show 12 * e + i' < 144 ∧ f ((12 * e + i') / 12) (12 + (12 * e + i') % 12) = w
      rw [e5, e6]
      exact ⟨by omega, (hr e (12 + i) e' (12 + i') he he' (by omega) (by omega)
        (h1'.trans h2'.symm)).trans h1'⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) hnd
    · intro q hq
      have h := (hf (q / 12) (12 + q % 12) (by omega) (by omega)).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp h, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      have hq1 : q < 144 := hq.1
      have hq2 : f (q / 12) (12 + q % 12) = w := hq.2
      have h := hf (q / 12) (12 + q % 12) (by omega) (by omega)
      rw [hq2] at h
      have h3 := rectW_tb w (q / 12) (q % 12) (by omega) (Nat.mod_lt _ (by norm_num)) h.2.1 h.2.2
      rwa [Nat.div_add_mod] at h3

theorem rectOK1_sound {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hlen : l.length = k + 1)
    (hR : Reach m l.toFinset k) : rectOK1 l = true := by
  obtain ⟨zs, he, hP⟩ := part_of_reach hnd hlen hR
  unfold rectOK1
  rw [← he]
  exact avOK1_sound hP

theorem rectOK_sound {m : Bool} {l : List ℕ} {k : ℕ} (n : ℕ) (hnd : l.Nodup)
    (hlen : l.length = k + 1) (hR : Reach m l.toFinset k) : rectOK n l = true := by
  obtain ⟨zs, he, hP⟩ := part_of_reach hnd hlen hR
  unfold rectOK
  rw [← he]
  exact avOK_sound n zs hP

/-- prune test: a tight state must pass the one-round rectangle test. -/
def rectP1 (l : List ℕ) (k : ℕ) : Bool := !(Nat.beq l.length (Nat.succ k)) || rectOK1 l

/-- prune test: a tight state must pass the `n`-round rectangle test. -/
def rectP (n : ℕ) (l : List ℕ) (k : ℕ) : Bool := !(Nat.beq l.length (Nat.succ k)) || rectOK n l

theorem rectP1_ok (m : Bool) : PruneOK m rectP1 := by
  intro l k hnd hR
  unfold rectP1
  cases h : Nat.beq l.length (Nat.succ k)
  · rfl
  · rw [rectOK1_sound hnd (Nat.eq_of_beq_eq_true h) hR]
    rfl

theorem rectP_ok (m : Bool) (n : ℕ) : PruneOK m (rectP n) := by
  intro l k hnd hR
  unfold rectP
  cases h : Nat.beq l.length (Nat.succ k)
  · rfl
  · rw [rectOK_sound n hnd (Nat.eq_of_beq_eq_true h) hR]
    rfl


-- ===== class rule, soundness side (second, independent proof): Reach => valid labelling =====
-- Invariant `ES`: rectangular envelopes covering the grid, labels, one rectangle per positive label.
-- Labels grow with every kept operand (newest label = largest), so nothing is ever shifted; the
-- labels of NOTES-search.md 3.4 are obtained at the very end by the flip `i -> K + 1 - i`.

namespace Lab2

/-- the cell (edge row `e`, independent row `i`) lies in `P(x)`. -/
def Cl (x e i : ℕ) : Prop := x.testBit e = true ∧ x.testBit i = false

/-- rectangle (as a predicate on cells). -/
def Rc (S : ℕ → ℕ → Prop) : Prop := ∀ e i e' i' : ℕ, S e i → S e' i' → S e i'

theorem cl_rc (x : ℕ) : Rc (Cl x) := fun _ _ _ _ h1 h2 => ⟨h1.1, h2.2⟩

/-- THE INVARIANT.  Envelope structure of width `j` on the live set `D`:
`env x` rectangles inside `P(x)` that cover the grid, labels `c x ≤ j`, rectangles `Pi n`;
equal labels have disjoint envelopes, a positive label `n` has its envelopes inside `Pi n`, and
`Pi n` is covered by the `P(y)` with `c y ≥ n`. -/
structure ES (D : Finset ℕ) (j : ℕ) (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ)
    (Pi : ℕ → ℕ → ℕ → Prop) : Prop where
  cov : ∀ e i, e < 12 → 12 ≤ i → ∃ x ∈ D, env x e i
  envR : ∀ x ∈ D, Rc (env x)
  envP : ∀ x ∈ D, ∀ e i, env x e i → Cl x e i
  s1 : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → c x = c y → ∀ e i, env x e i → env y e i → False
  s2 : ∀ x ∈ D, 1 ≤ c x → ∀ e i, env x e i → Pi (c x) e i
  piR : ∀ n, Rc (Pi n)
  s3 : ∀ n e i, 1 ≤ n → Pi n e i → ∃ y ∈ D, n ≤ c y ∧ Cl y e i
  lab : ∀ x ∈ D, c x ≤ j

theorem es_done : ES {4095} 0 (fun _ e i => Cl 4095 e i) (fun _ => 0) (fun _ _ _ => False) := by
  constructor
  · intro e i he hi
    refine ⟨4095, by simp, ?_, ?_⟩
    · rw [tb4095]; simpa using he
    · rw [tb4095]; simpa using hi
  · intro x _; exact cl_rc 4095
  · intro x hx e i h
    rw [Finset.mem_singleton.mp hx]; exact h
  · intro x hx y hy hxy
    exact absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy
  · intro x _ hc; exact absurd hc (Nat.not_succ_le_zero 0)
  · intro n e i e' i' h; exact False.elim h
  · intro n e i _ h; exact False.elim h
  · intro x _; exact Nat.le_refl 0

/-- label after `x` got the new top label `j + 1`. -/
def lab1 (c : ℕ → ℕ) (x j y : ℕ) : ℕ := if y = x then j + 1 else c y

theorem lab1_self (c : ℕ → ℕ) (x j : ℕ) : lab1 c x j x = j + 1 := if_pos rfl

theorem lab1_ne (c : ℕ → ℕ) (x j y : ℕ) (h : y ≠ x) : lab1 c x j y = c y := if_neg h

/-- a kept operand `x`: new top label, envelope and `Pi` equal to the whole rectangle `P(x)`. -/
theorem ES.promote {D : Finset ℕ} {j : ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : ES D j env c Pi) (x : ℕ) (hx : x ∈ D) :
    ES D (j + 1) (fun y e i => (y = x ∧ Cl x e i) ∨ (y ≠ x ∧ env y e i)) (lab1 c x j)
      (fun n e i => (n = j + 1 ∧ Cl x e i) ∨ (n ≠ j + 1 ∧ Pi n e i)) := by
  constructor
  · intro e i he hi
    obtain ⟨z, hz, h1⟩ := h.cov e i he hi
    by_cases hzx : z = x
    · refine ⟨x, hx, Or.inl ⟨rfl, ?_⟩⟩
      rw [← hzx]; exact h.envP z hz e i h1
    · exact ⟨z, hz, Or.inr ⟨hzx, h1⟩⟩
  · intro y hy e i e' i' h1 h2
    rcases h1 with ⟨a1, h1⟩ | ⟨a1, h1⟩ <;> rcases h2 with ⟨a2, h2⟩ | ⟨a2, h2⟩
    · exact Or.inl ⟨a1, cl_rc x e i e' i' h1 h2⟩
    · exact absurd a1 a2
    · exact absurd a2 a1
    · exact Or.inr ⟨a1, h.envR y hy e i e' i' h1 h2⟩
  · intro y hy e i h1
    rcases h1 with ⟨a1, h1⟩ | ⟨_, h1⟩
    · rw [a1]; exact h1
    · exact h.envP y hy e i h1
  · intro y hy z hz hyz hc e i h1 h2
    have ly := h.lab y hy
    have lz := h.lab z hz
    by_cases hyx : y = x
    · have hzx : z ≠ x := fun hh => hyz (hyx.trans hh.symm)
      rw [hyx, lab1_self, lab1_ne c x j z hzx] at hc
      omega
    · by_cases hzx : z = x
      · rw [hzx, lab1_self, lab1_ne c x j y hyx] at hc
        omega
      · rw [lab1_ne c x j y hyx, lab1_ne c x j z hzx] at hc
        rcases h1 with ⟨a1, _⟩ | ⟨_, h1⟩
        · exact hyx a1
        · rcases h2 with ⟨a2, _⟩ | ⟨_, h2⟩
          · exact hzx a2
          · exact h.s1 y hy z hz hyz hc e i h1 h2
  · intro y hy hc e i h1
    rcases h1 with ⟨a1, h1⟩ | ⟨a1, h1⟩
    · rw [a1, lab1_self]; exact Or.inl ⟨rfl, h1⟩
    · have ly := h.lab y hy
      rw [lab1_ne c x j y a1] at hc ⊢
      exact Or.inr ⟨by omega, h.s2 y hy hc e i h1⟩
  · intro n e i e' i' h1 h2
    rcases h1 with ⟨a1, h1⟩ | ⟨a1, h1⟩ <;> rcases h2 with ⟨a2, h2⟩ | ⟨a2, h2⟩
    · exact Or.inl ⟨a1, cl_rc x e i e' i' h1 h2⟩
    · exact absurd a1 a2
    · exact absurd a2 a1
    · exact Or.inr ⟨a1, h.piR n e i e' i' h1 h2⟩
  · intro n e i hn h1
    rcases h1 with ⟨a1, h1⟩ | ⟨a1, h1⟩
    · exact ⟨x, hx, by rw [lab1_self]; omega, h1⟩
    · obtain ⟨y, hy, h3, h4⟩ := h.s3 n e i hn h1
      have ly := h.lab y hy
      by_cases hyx : y = x
      · exact ⟨y, hy, by rw [hyx, lab1_self]; rw [hyx] at h3 ly; omega, h4⟩
      · exact ⟨y, hy, by rw [lab1_ne c x j y hyx]; exact h3, h4⟩
  · intro y hy
    have ly := h.lab y hy
    by_cases hyx : y = x
    · rw [hyx, lab1_self]
    · rw [lab1_ne c x j y hyx]; omega

/-- label after the gate `w` handed its label to the consumed operands. -/
def lab2 (D' : Finset ℕ) (c : ℕ → ℕ) (w x : ℕ) : ℕ := if x ∈ D' then c x else c w

theorem lab2_in (D' : Finset ℕ) (c : ℕ → ℕ) (w x : ℕ) (h : x ∈ D') : lab2 D' c w x = c x :=
  if_pos h

theorem lab2_out (D' : Finset ℕ) (c : ℕ → ℕ) (w x : ℕ) (h : x ∉ D') : lab2 D' c w x = c w :=
  if_neg h

/-- one backward step: the envelope of the gate `w` is split between its operands `u`
(cells with `s = true`) and `v`; a consumed operand inherits the label of `w`, a kept one (already
promoted: full envelope, label at least that of `w`) just absorbs its part. -/
theorem ES.split {D D' : Finset ℕ} {j : ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (h : ES D' j env c Pi) (u v w : ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (hwD : w ∉ D) (hw : w ∈ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D) (hrest : ∀ x ∈ D, x ∉ D' → x = u ∨ x = v)
    (s : ℕ → ℕ → Bool)
    (hsu : ∀ e i, Cl w e i → s e i = true → Cl u e i)
    (hsv : ∀ e i, Cl w e i → s e i = false → Cl v e i)
    (hsr : ∀ (b : Bool) (e i e' i' : ℕ), s e i = b → s e' i' = b → s e i' = b)
    (hpu : u ∈ D' → (∀ e i, Cl u e i → env u e i) ∧ c w ≤ c u)
    (hpv : v ∈ D' → (∀ e i, Cl v e i → env v e i) ∧ c w ≤ c v) :
    ES D j (fun x e i => (x ∈ D' ∧ env x e i) ∨ (x ∉ D' ∧ env w e i ∧ s e i = decide (x = u)))
      (lab2 D' c w) Pi := by
  have hvu : v ≠ u := Ne.symm huv
  have du : decide (u = u) = true := decide_eq_true rfl
  have dv : decide (v = u) = false := decide_eq_false hvu
  constructor
  · intro e i he hi
    obtain ⟨z, hz, h1⟩ := h.cov e i he hi
    by_cases hzw : z = w
    · rw [hzw] at h1
      have hcl := h.envP w hw e i h1
      cases hs : s e i
      · have h2 := hsv e i hcl hs
        by_cases hvD : v ∈ D'
        · exact ⟨v, hv, Or.inl ⟨hvD, (hpv hvD).1 e i h2⟩⟩
        · exact ⟨v, hv, Or.inr ⟨hvD, h1, hs.trans dv.symm⟩⟩
      · have h2 := hsu e i hcl hs
        by_cases huD : u ∈ D'
        · exact ⟨u, hu, Or.inl ⟨huD, (hpu huD).1 e i h2⟩⟩
        · exact ⟨u, hu, Or.inr ⟨huD, h1, hs.trans du.symm⟩⟩
    · exact ⟨z, hsub z hz hzw, Or.inl ⟨hz, h1⟩⟩
  · intro x _ e i e' i' h1 h2
    rcases h1 with ⟨a1, h1⟩ | ⟨a1, h1, b1⟩ <;> rcases h2 with ⟨a2, h2⟩ | ⟨a2, h2, b2⟩
    · exact Or.inl ⟨a1, h.envR x a1 e i e' i' h1 h2⟩
    · exact absurd a1 a2
    · exact absurd a2 a1
    · exact Or.inr ⟨a1, h.envR w hw e i e' i' h1 h2, hsr _ e i e' i' b1 b2⟩
  · intro x hx e i h1
    rcases h1 with ⟨a1, h1⟩ | ⟨a1, h1, b1⟩
    · exact h.envP x a1 e i h1
    · have hcl := h.envP w hw e i h1
      rcases hrest x hx a1 with hxu | hxv
      · rw [hxu] at b1 ⊢
        exact hsu e i hcl (b1.trans du)
      · rw [hxv] at b1 ⊢
        exact hsv e i hcl (b1.trans dv)
  · intro x hx y hy hxy hc e i h1 h2
    have hxw : x ≠ w := fun hh => hwD (hh ▸ hx)
    have hyw : y ≠ w := fun hh => hwD (hh ▸ hy)
    rcases h1 with ⟨a1, h1⟩ | ⟨a1, h1, b1⟩ <;> rcases h2 with ⟨a2, h2⟩ | ⟨a2, h2, b2⟩
    · rw [lab2_in D' c w x a1, lab2_in D' c w y a2] at hc
      exact h.s1 x a1 y a2 hxy hc e i h1 h2
    · rw [lab2_in D' c w x a1, lab2_out D' c w y a2] at hc
      exact h.s1 x a1 w hw hxw hc e i h1 h2
    · rw [lab2_out D' c w x a1, lab2_in D' c w y a2] at hc
      exact h.s1 w hw y a2 (Ne.symm hyw) hc e i h1 h2
    · have hd : decide (x = u) = decide (y = u) := b1.symm.trans b2
      rcases hrest x hx a1 with hxu | hxv <;> rcases hrest y hy a2 with hyu | hyv
      · exact hxy (hxu.trans hyu.symm)
      · rw [hxu, hyv, du, dv] at hd
        exact Bool.noConfusion hd
      · rw [hxv, hyu, du, dv] at hd
        exact Bool.noConfusion hd
      · exact hxy (hxv.trans hyv.symm)
  · intro x _ hc e i h1
    rcases h1 with ⟨a1, h1⟩ | ⟨a1, h1, _⟩
    · rw [lab2_in D' c w x a1] at hc ⊢
      exact h.s2 x a1 hc e i h1
    · rw [lab2_out D' c w x a1] at hc ⊢
      exact h.s2 w hw hc e i h1
  · exact h.piR
  · intro n e i hn hp
    obtain ⟨y, hy, hny, hcl⟩ := h.s3 n e i hn hp
    by_cases hyw : y = w
    · rw [hyw] at hny hcl
      cases hs : s e i
      · have h2 := hsv e i hcl hs
        by_cases hvD : v ∈ D'
        · exact ⟨v, hv, by rw [lab2_in D' c w v hvD]; exact le_trans hny (hpv hvD).2, h2⟩
        · exact ⟨v, hv, by rw [lab2_out D' c w v hvD]; exact hny, h2⟩
      · have h2 := hsu e i hcl hs
        by_cases huD : u ∈ D'
        · exact ⟨u, hu, by rw [lab2_in D' c w u huD]; exact le_trans hny (hpu huD).2, h2⟩
        · exact ⟨u, hu, by rw [lab2_out D' c w u huD]; exact hny, h2⟩
    · exact ⟨y, hsub y hy hyw, by rw [lab2_in D' c w y hy]; exact hny, hcl⟩
  · intro x _
    by_cases hx' : x ∈ D'
    · rw [lab2_in D' c w x hx']; exact h.lab x hx'
    · rw [lab2_out D' c w x hx']; exact h.lab w hw

/-- promote the kept operands of a step (`u` first, then `v`). -/
theorem es_prom {D' : Finset ℕ} {j : ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (hK : ES D' j env c Pi) (u v w : ℕ) (hw : w ∈ D') (huw : u ≠ w)
    (hvw : v ≠ w) (huv : u ≠ v) (ka kb : Bool) (hua : u ∈ D' ↔ ka = true)
    (hvb : v ∈ D' ↔ kb = true) :
    ∃ (j2 : ℕ) (env2 : ℕ → ℕ → ℕ → Prop) (c2 : ℕ → ℕ) (Pi2 : ℕ → ℕ → ℕ → Prop),
      ES D' j2 env2 c2 Pi2 ∧ j2 = j + (cond ka 1 0 + cond kb 1 0) ∧
      (u ∈ D' → (∀ e i, Cl u e i → env2 u e i) ∧ c2 w ≤ c2 u) ∧
      (v ∈ D' → (∀ e i, Cl v e i → env2 v e i) ∧ c2 w ≤ c2 v) := by
  have lw := hK.lab w hw
  cases ka <;> cases kb
  · exact ⟨j, env, c, Pi, hK, rfl, fun h => Bool.noConfusion (hua.mp h),
      fun h => Bool.noConfusion (hvb.mp h)⟩
  · refine ⟨_, _, _, _, hK.promote v (hvb.mpr rfl), rfl, fun h => Bool.noConfusion (hua.mp h),
      fun _ => ⟨fun e i hc => Or.inl ⟨rfl, hc⟩, ?_⟩⟩
    rw [lab1_self, lab1_ne c v j w (Ne.symm hvw)]
    omega
  · refine ⟨_, _, _, _, hK.promote u (hua.mpr rfl), rfl,
      fun _ => ⟨fun e i hc => Or.inl ⟨rfl, hc⟩, ?_⟩, fun h => Bool.noConfusion (hvb.mp h)⟩
    rw [lab1_self, lab1_ne c u j w (Ne.symm huw)]
    omega
  · refine ⟨_, _, _, _, (hK.promote u (hua.mpr rfl)).promote v (hvb.mpr rfl), rfl,
      fun _ => ⟨fun e i hc => Or.inr ⟨huv, Or.inl ⟨rfl, hc⟩⟩, ?_⟩,
      fun _ => ⟨fun e i hc => Or.inl ⟨rfl, hc⟩, ?_⟩⟩
    · rw [lab1_ne _ v (j + 1) w (Ne.symm hvw), lab1_ne c u j w (Ne.symm huw),
        lab1_ne _ v (j + 1) u huv, lab1_self]
      omega
    · rw [lab1_ne _ v (j + 1) w (Ne.symm hvw), lab1_ne c u j w (Ne.symm huw), lab1_self]
      omega

theorem cond_sum (b : Bool) : (cond b 1 0 : ℕ) + cond b 0 1 = 1 := by cases b <;> rfl

/-- **Lemma A.**  A state that reaches the target within `k` steps carries an envelope structure
whose width is at most the number of spare keeps `k + 1 - |D|`. -/
theorem es_of_reach {m : Bool} {D : Finset ℕ} {k : ℕ} (h : Reach m D k) :
    ∃ (j : ℕ) (env : ℕ → ℕ → ℕ → Prop) (c : ℕ → ℕ) (Pi : ℕ → ℕ → ℕ → Prop),
      ES D j env c Pi ∧ j + D.card ≤ k + 1 := by
  induction h with
  | done k => exact ⟨0, _, _, _, es_done, by simp⟩
  | step D k u v w ka kb hu hv hw hd hb hR ih =>
    obtain ⟨j, env, c, Pi, hK, hj⟩ := ih
    have hwD : w ∉ D := fun hm => by
      have := hd w hm
      rw [blk_refl] at this
      exact Bool.noConfusion this
    have hwu : w ≠ u := fun h => hwD (h ▸ hu)
    have hwv : w ≠ v := fun h => hwD (h ▸ hv)
    have huv : u ≠ v := by
      intro huv
      rw [← huv] at hw
      rcases hw with hw | hw
      · rw [Nat.and_self] at hw; exact hwu hw
      · rw [Nat.or_self] at hw; exact hwu hw
    have hwF : w ∉ D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)) :=
      fun hm => hwD (Finset.mem_of_mem_filter _ hm)
    rw [Finset.card_insert_of_notMem hwF] at hj
    have hsz := size_lb2 D u v ka kb
    have hua : u ∈ insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) ↔
        ka = true := by
      rw [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (h | ⟨_, h, _⟩)
        · exact absurd h.symm hwu
        · exact h.resolve_right (fun hh => hh rfl)
      · intro h
        exact Or.inr ⟨hu, Or.inl h, Or.inr huv⟩
    have hvb : v ∈ insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) ↔
        kb = true := by
      rw [Finset.mem_insert, Finset.mem_filter]
      constructor
      · rintro (h | ⟨_, _, h⟩)
        · exact absurd h.symm hwv
        · exact h.resolve_right (fun hh => hh rfl)
      · intro h
        exact Or.inr ⟨hv, Or.inr (Ne.symm huv), Or.inl h⟩
    have hwm : w ∈ insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) :=
      Finset.mem_insert_self _ _
    obtain ⟨j2, env2, c2, Pi2, hK2, hj2, hpu, hpv⟩ :=
      es_prom hK u v w hwm (Ne.symm hwu) (Ne.symm hwv) huv ka kb hua hvb
    have hsub : ∀ x ∈ insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))),
        x ≠ w → x ∈ D := by
      intro x hx hxw
      rcases Finset.mem_insert.mp hx with h | h
      · exact absurd h hxw
      · exact Finset.mem_of_mem_filter _ h
    have hrest : ∀ x ∈ D,
        x ∉ insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v))) →
        x = u ∨ x = v := by
      intro x hx hn
      by_cases h1 : x = u
      · exact Or.inl h1
      · by_cases h2 : x = v
        · exact Or.inr h2
        · exact absurd (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨hx, Or.inr h1, Or.inr h2⟩)) hn
    have hfin : ∃ (env3 : ℕ → ℕ → ℕ → Prop) (c3 : ℕ → ℕ), ES D j2 env3 c3 Pi2 := by
      rcases hw with hw | hw
      · rw [hw] at hwD hwm hsub hpu hpv
        exact ⟨_, _, hK2.split u v (u &&& v) hu hv huv hwD hwm hsub hrest
          (fun _ i => !(u.testBit i))
          (fun e i h1 h3 => and_cu u v e i h1.1 h1.2 h3)
          (fun e i h1 h3 => and_cv u v e i h1.1 h1.2 h3)
          (fun b e i e' i' _ h2 => h2) hpu hpv⟩
      · rw [hw] at hwD hwm hsub hpu hpv
        exact ⟨_, _, hK2.split u v (u ||| v) hu hv huv hwD hwm hsub hrest
          (fun e _ => u.testBit e)
          (fun e i h1 h3 => or_cu u v e i h1.1 h1.2 h3)
          (fun e i h1 h3 => or_cv u v e i h1.1 h1.2 h3)
          (fun b e i e' i' h1 _ => h1) hpu hpv⟩
    obtain ⟨env3, c3, hK3⟩ := hfin
    refine ⟨j2, env3, c3, Pi2, hK3, ?_⟩
    have e1 := cond_sum ka
    have e2 := cond_sum kb
    omega

-- from cells to the 144-bit masks of the checker (cell `(e, 12 + i)` = bit `12 * e + i`)

theorem cl_bit (x q : ℕ) (hq : q < 144) (h : Cl x (q / 12) (12 + q % 12)) :
    (rectW x).testBit q = true := by
  have h3 := rectW_tb x (q / 12) (q % 12) (by omega) (Nat.mod_lt _ (by norm_num)) h.1 h.2
  rwa [Nat.div_add_mod] at h3

/-- the private hull of a word lies in its envelope. -/
theorem ES.priv_env {l : List ℕ} {j : ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (hE : ES l.toFinset j env c Pi) : ∀ y ∈ l, ∀ q,
    (priv (tw (l.map rectW) 0 0) (rectW y)).testBit q = true →
    q < 144 ∧ env y (q / 12) (12 + q % 12) := by
  intro y hy q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land (rectW y) (Nat.xor (tw (l.map rectW) 0 0) full)).testBit x = true →
      env y (x / 12) (12 + x % 12) := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (l.map rectW) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z, hz, hzq⟩ := hE.cov (x / 12) (12 + x % 12) (by omega) (by omega)
    have hzl : z ∈ l := List.mem_toFinset.mp hz
    by_cases hzz : z = y
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) l hpw z hzl y hy hzz
        ⟨cl_bit z x hx (hE.envP z hz _ _ hzq), hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have e1 : (12 * (q / 12) + i) / 12 = q / 12 := by omega
  have e2 : (12 * (q / 12) + i) % 12 = i := by omega
  have e3 : (12 * e' + q % 12) / 12 = e' := by omega
  have e4 : (12 * e' + q % 12) % 12 = q % 12 := by omega
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  exact ⟨hq144, hE.envR y (List.mem_toFinset.mpr hy) _ _ _ _ h1 h2⟩

/-- a valid labelling of the words of `l` with `K` spare keeps (`T` = cells in at least two
rectangles, `priv T (rectW x)` = hull of the private cells of `x`):
labels at most `K`; words with the same label have disjoint private hulls; for every label `i ≥ 1`
the hull of any cell set inside the private hulls of the words labelled `i` is covered by the
rectangles of the words labelled `1..i`; every private hull lies in its own rectangle.
(Conditions (1), (2) of the class rule, NOTES-search.md 3.4, follow by restricting `c` to the
conflict words; the rule's cover set additionally contains the conflict-free words.) -/
def ValidLab (l : List ℕ) (K : ℕ) (c : ℕ → ℕ) : Prop :=
  (∀ x ∈ l, c x ≤ K) ∧
  (∀ x ∈ l, ∀ y ∈ l, x ≠ y → c x = c y →
    Nat.land (priv (tw (l.map rectW) 0 0) (rectW x)) (priv (tw (l.map rectW) 0 0) (rectW y)) = 0) ∧
  (∀ i U : ℕ, 1 ≤ i →
    (∀ q, U.testBit q = true →
      ∃ x ∈ l, c x = i ∧ (priv (tw (l.map rectW) 0 0) (rectW x)).testBit q = true) →
    ∀ q, (hull U).testBit q = true → ∃ y ∈ l, 1 ≤ c y ∧ c y ≤ i ∧ (rectW y).testBit q = true) ∧
  (∀ x ∈ l, ∀ q, (priv (tw (l.map rectW) 0 0) (rectW x)).testBit q = true →
    (rectW x).testBit q = true)

/-- the labels of the rule: positive labels are reversed (`n -> K + 1 - n`). -/
def flipL (c : ℕ → ℕ) (K x : ℕ) : ℕ := if c x = 0 then 0 else K + 1 - c x

theorem flipL_cases (c : ℕ → ℕ) (K x : ℕ) :
    (c x = 0 ∧ flipL c K x = 0) ∨ (1 ≤ c x ∧ flipL c K x = K + 1 - c x) := by
  unfold flipL
  by_cases h0 : c x = 0
  · rw [if_pos h0]; exact Or.inl ⟨h0, rfl⟩
  · rw [if_neg h0]; exact Or.inr ⟨by omega, rfl⟩

/-- **Lemma B.** -/
theorem ES.validLab {l : List ℕ} {j : ℕ} {env : ℕ → ℕ → ℕ → Prop} {c : ℕ → ℕ}
    {Pi : ℕ → ℕ → ℕ → Prop} (hE : ES l.toFinset j env c Pi) (K : ℕ) (hK : j ≤ K) :
    ValidLab l K (flipL c K) := by
  have lab : ∀ x ∈ l, c x ≤ K := fun x hx => le_trans (hE.lab x (List.mem_toFinset.mpr hx)) hK
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have := lab x hx
    rcases flipL_cases c K x with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
  · intro x hx y hy hxy hc
    have lx := lab x hx
    have ly := lab y hy
    have hcc : c x = c y := by
      rcases flipL_cases c K x with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
        rcases flipL_cases c K y with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
    exact land_disj _ _ (fun q h1 h2 =>
      hE.s1 x (List.mem_toFinset.mpr hx) y (List.mem_toFinset.mpr hy) hxy hcc _ _
        (hE.priv_env x hx q h1).2 (hE.priv_env y hy q h2).2)
  · intro i U hi hU q hq
    obtain ⟨hq144, a, e', ha, he', h1, h2⟩ := hull_spec _ q hq
    obtain ⟨x1, hx1, hc1, hb1⟩ := hU _ h1
    obtain ⟨x2, hx2, hc2, hb2⟩ := hU _ h2
    have l1 := lab x1 hx1
    have l2 := lab x2 hx2
    have n1 : 1 ≤ c x1 ∧ c x1 = K + 1 - i := by
      rcases flipL_cases c K x1 with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
    have n2 : 1 ≤ c x2 ∧ c x2 = K + 1 - i := by
      rcases flipL_cases c K x2 with ⟨_, h3⟩ | ⟨_, h3⟩ <;> omega
    have hp1 := hE.s2 x1 (List.mem_toFinset.mpr hx1) n1.1 _ _ (hE.priv_env x1 hx1 _ hb1).2
    have hp2 := hE.s2 x2 (List.mem_toFinset.mpr hx2) n2.1 _ _ (hE.priv_env x2 hx2 _ hb2).2
    have e1 : (12 * (q / 12) + a) / 12 = q / 12 := by omega
    have e2 : (12 * (q / 12) + a) % 12 = a := by omega
    have e3 : (12 * e' + q % 12) / 12 = e' := by omega
    have e4 : (12 * e' + q % 12) % 12 = q % 12 := by omega
    rw [n1.2, e1, e2] at hp1
    rw [n2.2, e3, e4] at hp2
    have h3 := hE.piR _ _ _ _ _ hp1 hp2
    obtain ⟨y, hy, hny, hcl⟩ := hE.s3 _ _ _ (by omega) h3
    have hyl : y ∈ l := List.mem_toFinset.mp hy
    have ly := lab y hyl
    refine ⟨y, hyl, ?_, ?_, cl_bit y q hq144 hcl⟩
    · rcases flipL_cases c K y with ⟨_, h4⟩ | ⟨_, h4⟩ <;> omega
    · rcases flipL_cases c K y with ⟨_, h4⟩ | ⟨_, h4⟩ <;> omega
  · intro x hx q hq
    obtain ⟨hq144, h1⟩ := hE.priv_env x hx q hq
    exact cl_bit x q hq144 (hE.envP x (List.mem_toFinset.mpr hx) _ _ h1)

/-- **THE LEMMA (either mode `m`).**  A state that reaches the target within `k` steps has a valid
labelling of its words with labels `0 .. K`, `K = k + 1 - |l|`. -/
theorem reach_validLab {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup)
    (hR : Reach m l.toFinset k) : ∃ c : ℕ → ℕ, ValidLab l (Nat.sub (Nat.succ k) l.length) c := by
  obtain ⟨j, env, c, Pi, hE, hj⟩ := es_of_reach hR
  rw [List.toFinset_card_of_nodup hnd] at hj
  have hjK : j ≤ Nat.sub (Nat.succ k) l.length := by
    show j ≤ (k + 1) - l.length
    omega
  exact ⟨_, hE.validLab _ hjK⟩

end Lab2

end PEqualNP.Outside.L_meta_3420
