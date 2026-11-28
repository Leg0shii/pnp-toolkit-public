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
