-- ===== a faster, fully verified class rule (names end in F) =====
-- Same rule as `classR` (ClassPartB), searched differently:
-- * classes are triples (U, H, Q): union of private hulls, H = hull U (stored, not recomputed), union of rectangles;
-- * one pass over the classes per word (no get/set): at class i the label i is tried, then the test
--   `H_i` covered by `acc_i` (the cover set without the current word) lets the pass go on; label 0 is tried last.
--   Per feasible label one hull and one cover test; unchanged classes are never re-tested;
-- * static vertex order: next = most neighbours already placed (ties: list order);
-- * tight states (K = 0) use the one-round rectangle test `hullsOK'`.
-- Raw recursors only (kernel-friendly); soundness is proved directly on these definitions.

def subF (h c : ℕ) : Bool := Nat.beq (Nat.land h c) h

theorem bor_tt (a : Bool) : bor a (band true true) = true := by cases a <;> rfl

/-- one pass over the classes for a word with private hull `h` and rectangle `a`;
`acc`: cover set so far, `k`: continuation on the rebuilt class list, `k0`: the label-0 attempt. -/
def tryF (h a : ℕ) (st : List (ℕ × ℕ × ℕ)) : ℕ → (List (ℕ × ℕ × ℕ) → Bool) → Bool → Bool :=
  @List.rec (ℕ × ℕ × ℕ) (fun _ => ℕ → (List (ℕ × ℕ × ℕ) → Bool) → Bool → Bool)
    (fun _ _ k0 => k0)
    (fun c tl ih acc k k0 =>
      bor (band (Nat.beq (Nat.land c.1 h) 0)
            (band (subF (hull (Nat.lor c.1 h)) (Nat.lor (Nat.lor acc c.2.2) a))
              (k ((Nat.lor c.1 h, hull (Nat.lor c.1 h), Nat.lor c.2.2 a) :: tl))))
          (band (subF c.2.1 (Nat.lor acc c.2.2))
            (ih (Nat.lor acc c.2.2) (fun st' => k (c :: st')) k0))) st

theorem tryF_nil (h a acc : ℕ) (k : List (ℕ × ℕ × ℕ) → Bool) (k0 : Bool) :
    tryF h a [] acc k k0 = k0 := rfl

theorem tryF_cons (h a acc : ℕ) (c : ℕ × ℕ × ℕ) (tl : List (ℕ × ℕ × ℕ))
    (k : List (ℕ × ℕ × ℕ) → Bool) (k0 : Bool) :
    tryF h a (c :: tl) acc k k0 =
      bor (band (Nat.beq (Nat.land c.1 h) 0)
            (band (subF (hull (Nat.lor c.1 h)) (Nat.lor (Nat.lor acc c.2.2) a))
              (k ((Nat.lor c.1 h, hull (Nat.lor c.1 h), Nat.lor c.2.2 a) :: tl))))
          (band (subF c.2.1 (Nat.lor acc c.2.2))
            (tryF h a tl (Nat.lor acc c.2.2) (fun st' => k (c :: st')) k0)) := rfl

/-- union of the rectangles of the items (item = rectangle, private hull). -/
def orI (l : List (ℕ × ℕ)) : ℕ := @List.rec (ℕ × ℕ) (fun _ => ℕ) 0 (fun it _ ih => Nat.lor it.1 ih) l

/-- label the conflict words one at a time (`U0`: union of the hulls with label 0). -/
def goF (base : ℕ) (vs : List (ℕ × ℕ)) : ℕ → List (ℕ × ℕ × ℕ) → Bool :=
  @List.rec (ℕ × ℕ) (fun _ => ℕ → List (ℕ × ℕ × ℕ) → Bool) (fun _ _ => true)
    (fun it tl ih U0 st => tryF it.2 it.1 st (Nat.lor base (orI tl)) (ih U0)
      (band (Nat.beq (Nat.land U0 it.2) 0) (ih (Nat.lor U0 it.2) st))) vs

/-- the hull of a class is covered by the rectangles of the words labelled `1 .. n`. -/
theorem cls_cov {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop}
    (hM : MS l j Env c PiM) {Dn : ℕ → Prop} {n U Q : ℕ} (hn : 1 ≤ n)
    (hc : Cls l Env c Dn n U Q) (acc : ℕ)
    (hacc : ∀ y ∈ l, 1 ≤ c y → c y ≤ n → ∀ q, (rectW y).testBit q = true →
      acc.testBit q = true) : subF (hull U) acc = true := by
  have e1 : Nat.land (hull U) acc = hull U := by
    apply land_sub
    intro q hq
    obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
    obtain ⟨y1, hy1, _, hc1, hE1⟩ := hc.1 _ ha
    obtain ⟨y2, hy2, _, hc2, hE2⟩ := hc.1 _ hb
    have hp1 := hM.s2 y1 hy1 (by omega) _ hE1
    have hp2 := hM.s2 y2 hy2 (by omega) _ hE2
    rw [hc1] at hp1
    rw [hc2] at hp2
    have h3 := hM.piR n (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
      hp1 hp2
    rw [Nat.div_add_mod] at h3
    obtain ⟨y, hy, h4, h5, h6⟩ := hM.s3 n q hn h3
    exact hacc y hy h4 h5 q h6
  unfold subF
  rw [e1]
  exact Nat.beq_refl _

/-- following the labelling `c`, the pass for the word `x` succeeds. -/
theorem tryF_sound {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop}
    (hM : MS l j Env c PiM) (Dn : ℕ → Prop) (x h : ℕ) (hxl : x ∈ l) (hxD : ¬ Dn x)
    (hh : ∀ q, h.testBit q = true → Env x q) (k0 : Bool) :
    ∀ (st : List (ℕ × ℕ × ℕ)) (n acc : ℕ) (k : List (ℕ × ℕ × ℕ) → Bool), 1 ≤ n →
    (∀ p T, st[p]? = some T → Cls l Env c Dn (n + p) T.1 T.2.2 ∧ T.2.1 = hull T.1) →
    (∀ y ∈ l, (¬ (Dn y ∨ y = x) ∨ (1 ≤ c y ∧ c y < n)) → ∀ q, (rectW y).testBit q = true →
      acc.testBit q = true) →
    (c x < n → k0 = true) →
    (n ≤ c x → c x < n + st.length ∧ ∀ T, st[c x - n]? = some T →
      k (st.set (c x - n) (Nat.lor T.1 h, hull (Nat.lor T.1 h), Nat.lor T.2.2 (rectW x))) = true) →
    tryF h (rectW x) st acc k k0 = true := by
  intro st
  induction st with
  | nil =>
    intro n acc k hn hst hacc h0 h1
    rw [tryF_nil]
    by_cases hlt : c x < n
    · exact h0 hlt
    · have h2 := (h1 (by omega)).1
      rw [List.length_nil] at h2
      omega
  | cons T0 tl ih =>
    intro n acc k hn hst hacc h0 h1
    rw [tryF_cons]
    have hT0 := hst 0 T0 (by simp)
    rw [Nat.add_zero] at hT0
    by_cases hcx : c x = n
    · obtain ⟨_, hk⟩ := h1 (by omega)
      have e0 : c x - n = 0 := by omega
      rw [e0] at hk
      have hk' := hk T0 (by simp)
      rw [List.set_cons_zero] at hk'
      have e1 : Nat.beq (Nat.land T0.1 h) 0 = true := by
        have hz : Nat.land T0.1 h = 0 := by
          apply land_disj
          intro q q1 q2
          obtain ⟨y, hy, hd, hc, he⟩ := hT0.1.1 q q1
          have hyx : y ≠ x := fun e => hxD (e ▸ hd)
          exact hM.s1 y hy x hxl hyx (hc.trans hcx.symm) q he (hh q q2)
        rw [hz]
        rfl
      have hcl : Cls l Env c (fun y => Dn y ∨ y = x) n (Nat.lor T0.1 h)
          (Nat.lor T0.2.2 (rectW x)) := by
        refine ⟨fun q hq => ?_, fun y hy hd hc q hq => ?_⟩
        · rw [tb_lor, Bool.or_eq_true] at hq
          rcases hq with hq | hq
          · obtain ⟨y, hy, hd, hc, he⟩ := hT0.1.1 q hq
            exact ⟨y, hy, Or.inl hd, hc, he⟩
          · exact ⟨x, hxl, Or.inr rfl, hcx, hh q hq⟩
        · rw [tb_lor, Bool.or_eq_true]
          rcases hd with hd | hd
          · exact Or.inl (hT0.1.2 y hy hd hc q hq)
          · rw [hd] at hq
            exact Or.inr hq
      have e2 : subF (hull (Nat.lor T0.1 h)) (Nat.lor (Nat.lor acc T0.2.2) (rectW x)) = true := by
        apply cls_cov hM hn hcl
        intro y hy h4 h5 q hq
        rw [tb_lor, tb_lor, Bool.or_eq_true, Bool.or_eq_true]
        by_cases hlt : c y < n
        · exact Or.inl (Or.inl (hacc y hy (Or.inr ⟨h4, hlt⟩) q hq))
        · by_cases hd : Dn y
          · exact Or.inl (Or.inr (hT0.1.2 y hy hd (by omega) q hq))
          · by_cases hyx : y = x
            · rw [hyx] at hq
              exact Or.inr hq
            · exact Or.inl (Or.inl (hacc y hy (Or.inl (not_or.mpr ⟨hd, hyx⟩)) q hq))
      rw [e1, e2, hk']
      rfl
    · have hacc' : ∀ y ∈ l, (¬ (Dn y ∨ y = x) ∨ (1 ≤ c y ∧ c y < n + 1)) → ∀ q,
          (rectW y).testBit q = true → (Nat.lor acc T0.2.2).testBit q = true := by
        intro y hy hcase q hq
        rw [tb_lor, Bool.or_eq_true]
        by_cases hd : Dn y
        · by_cases hcn : c y = n
          · exact Or.inr (hT0.1.2 y hy hd hcn q hq)
          · rcases hcase with h' | h'
            · exact absurd (Or.inl hd) h'
            · exact Or.inl (hacc y hy (Or.inr ⟨h'.1, by omega⟩) q hq)
        · by_cases hyx : y = x
          · rcases hcase with h' | h'
            · exact absurd (Or.inr hyx) h'
            · have e : c y = c x := by rw [hyx]
              exact Or.inl (hacc y hy (Or.inr ⟨h'.1, by omega⟩) q hq)
          · exact Or.inl (hacc y hy (Or.inl (not_or.mpr ⟨hd, hyx⟩)) q hq)
      have e3 : subF T0.2.1 (Nat.lor acc T0.2.2) = true := by
        rw [hT0.2]
        apply cls_cov hM hn hT0.1
        intro y hy h4 h5 q hq
        exact hacc' y hy (Or.inr ⟨h4, by omega⟩) q hq
      have e4 := ih (n + 1) (Nat.lor acc T0.2.2) (fun st' => k (T0 :: st')) (by omega)
        (fun p T ht => by
          have h7 := hst (p + 1) T (by simpa using ht)
          have e : n + (p + 1) = n + 1 + p := by omega
          rw [e] at h7
          exact h7) hacc' (fun hlt => h0 (by omega))
        (fun hle => by
          obtain ⟨hlen, hk⟩ := h1 (by omega)
          rw [List.length_cons] at hlen
          refine ⟨by omega, fun T hT => ?_⟩
          have e : c x - n = (c x - (n + 1)) + 1 := by omega
          have h8 := hk T (by rw [e]; simpa using hT)
          rw [e, List.set_cons_succ] at h8
          exact h8)
      rw [e3, e4]
      exact bor_tt _

theorem orI_tb (t q : ℕ) : ∀ ws : List ℕ, ∀ y ∈ ws, (rectW y).testBit q = true →
    (orI (ws.map (fun x => (rectW x, priv t (rectW x))))).testBit q = true := by
  intro ws
  induction ws with
  | nil => intro y hy; simp at hy
  | cons a ws ih =>
    intro y hy hq
    show (Nat.lor (rectW a) (orI (ws.map (fun x => (rectW x, priv t (rectW x)))))).testBit q = true
    rw [tb_lor, Bool.or_eq_true]
    rcases List.mem_cons.mp hy with hya | hy
    · rw [hya] at hq
      exact Or.inl hq
    · exact Or.inr (ih y hy hq)

theorem goF_sound {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop}
    (hM : MS l j Env c PiM) (t base : ℕ)
    (HH : ∀ y ∈ l, ∀ q, (priv t (rectW y)).testBit q = true → Env y q) :
    ∀ (ws : List ℕ) (U0 : ℕ) (st : List (ℕ × ℕ × ℕ)) (Dn : ℕ → Prop),
    (∀ x ∈ ws, x ∈ l ∧ ¬ Dn x) → ws.Nodup →
    (∀ y ∈ l, ¬ Dn y → y ∉ ws → ∀ q, (rectW y).testBit q = true → base.testBit q = true) →
    (∀ q, U0.testBit q = true → ∃ y ∈ l, Dn y ∧ c y = 0 ∧ Env y q) →
    (∀ p T, st[p]? = some T → Cls l Env c Dn (1 + p) T.1 T.2.2 ∧ T.2.1 = hull T.1) →
    (∀ x ∈ l, c x ≤ st.length) →
    goF base (ws.map (fun x => (rectW x, priv t (rectW x)))) U0 st = true := by
  intro ws
  induction ws with
  | nil => intros; rfl
  | cons x ws ih =>
    intro U0 st Dn hws hnd hbase hU0 hst hlab
    obtain ⟨hxl, hxD⟩ := hws x List.mem_cons_self
    rw [List.nodup_cons] at hnd
    obtain ⟨hxws, hnd'⟩ := hnd
    have hmono : ∀ y, Dn y → (Dn y ∨ y = x) := fun y h => Or.inl h
    have hws' : ∀ y ∈ ws, y ∈ l ∧ ¬ (Dn y ∨ y = x) := by
      intro y hy
      refine ⟨(hws y (List.mem_cons_of_mem _ hy)).1, ?_⟩
      rintro (h | h)
      · exact (hws y (List.mem_cons_of_mem _ hy)).2 h
      · exact hxws (h ▸ hy)
    have hbase' : ∀ y ∈ l, ¬ (Dn y ∨ y = x) → y ∉ ws → ∀ q, (rectW y).testBit q = true →
        base.testBit q = true := by
      intro y hy hd hyw
      refine hbase y hy (fun h => hd (Or.inl h)) (fun hm => ?_)
      rcases List.mem_cons.mp hm with h | h
      · exact hd (Or.inr h)
      · exact hyw h
    have hb : ∀ y ∈ l, (¬ (Dn y ∨ y = x) ∨ (1 ≤ c y ∧ c y < 1)) → ∀ q,
        (rectW y).testBit q = true →
        (Nat.lor base (orI (ws.map (fun x => (rectW x, priv t (rectW x)))))).testBit q = true := by
      intro y hy hcase q hq
      rcases hcase with hd | hd
      · rw [tb_lor, Bool.or_eq_true]
        by_cases hyw : y ∈ ws
        · exact Or.inr (orI_tb t q ws y hyw hq)
        · exact Or.inl (hbase' y hy hd hyw q hq)
      · omega
    show tryF (priv t (rectW x)) (rectW x) st
      (Nat.lor base (orI (ws.map (fun x => (rectW x, priv t (rectW x))))))
      (goF base (ws.map (fun x => (rectW x, priv t (rectW x)))) U0)
      (band (Nat.beq (Nat.land U0 (priv t (rectW x))) 0)
        (goF base (ws.map (fun x => (rectW x, priv t (rectW x))))
          (Nat.lor U0 (priv t (rectW x))) st)) = true
    refine tryF_sound hM Dn x _ hxl hxD (HH x hxl) _ st 1 _ _ le_rfl hst hb ?_ ?_
    · intro hc0
      have hc0' : c x = 0 := by omega
      have hst' : ∀ p T, st[p]? = some T →
          Cls l Env c (fun y => Dn y ∨ y = x) (1 + p) T.1 T.2.2 ∧ T.2.1 = hull T.1 :=
        fun p T ht => ⟨cls_mono hmono (fun y _ hd hnd => by
          rcases hd with h | h
          · exact absurd h hnd
          · rw [h]; omega) (hst p T ht).1, (hst p T ht).2⟩
      have e1 : Nat.land U0 (priv t (rectW x)) = 0 := by
        apply land_disj
        intro q h1 h2
        obtain ⟨y, hy, hd, hc, he⟩ := hU0 q h1
        have hyx : y ≠ x := fun h => hxD (h ▸ hd)
        exact hM.s1 y hy x hxl hyx (hc.trans hc0'.symm) q he (HH x hxl q h2)
      have e3 := ih (Nat.lor U0 (priv t (rectW x))) st (fun y => Dn y ∨ y = x) hws' hnd' hbase'
        (fun q hq => by
          rw [tb_lor, Bool.or_eq_true] at hq
          rcases hq with hq | hq
          · obtain ⟨y, hy, hd, hc, he⟩ := hU0 q hq
            exact ⟨y, hy, Or.inl hd, hc, he⟩
          · exact ⟨x, hxl, Or.inr rfl, hc0', HH x hxl q hq⟩) hst' hlab
      rw [e1, e3]
      rfl
    · intro hc1
      have hlen := hlab x hxl
      have ht0 : c x - 1 < st.length := by omega
      refine ⟨by omega, fun T hT => ?_⟩
      have hcls := (hst (c x - 1) T hT).1
      have ecx : 1 + (c x - 1) = c x := by omega
      rw [ecx] at hcls
      refine ih U0 _ (fun y => Dn y ∨ y = x) hws' hnd' hbase'
        (fun q hq => by
          obtain ⟨y, hy, hd, hc, he⟩ := hU0 q hq
          exact ⟨y, hy, Or.inl hd, hc, he⟩) ?_ (fun y hy => by
          rw [List.length_set]; exact hlab y hy)
      intro p T' ht
      by_cases htt : p = c x - 1
      · rw [htt, List.getElem?_set_self ht0] at ht
        rw [← Option.some.inj ht, htt, ecx]
        refine ⟨⟨fun q hq => ?_, fun y hy hd hc q hq => ?_⟩, rfl⟩
        · have hq' : (Nat.lor T.1 (priv t (rectW x))).testBit q = true := hq
          rw [tb_lor, Bool.or_eq_true] at hq'
          rcases hq' with hq' | hq'
          · obtain ⟨y, hy, hd, hc, he⟩ := hcls.1 q hq'
            exact ⟨y, hy, Or.inl hd, hc, he⟩
          · exact ⟨x, hxl, Or.inr rfl, rfl, HH x hxl q hq'⟩
        · show (Nat.lor T.2.2 (rectW x)).testBit q = true
          rw [tb_lor, Bool.or_eq_true]
          rcases hd with hd | hd
          · exact Or.inl (hcls.2 y hy hd hc q hq)
          · rw [hd] at hq
            exact Or.inr hq
      · rw [List.getElem?_set_ne (fun h => htt h.symm)] at ht
        exact ⟨cls_mono hmono (fun y _ hd hnd => by
          rcases hd with h | h
          · exact absurd h hnd
          · rw [h]; omega) (hst p T' ht).1, (hst p T' ht).2⟩

-- setup: items (rectangle, private hull), free words, conflict words

def mapPH (t : ℕ) (as : List ℕ) : List (ℕ × ℕ) :=
  @List.rec ℕ (fun _ => List (ℕ × ℕ)) [] (fun a _ ih => (a, priv t a) :: ih) as

theorem mapPH_eq (t : ℕ) (l : List ℕ) :
    mapPH t (l.map rectW) = l.map (fun x => (rectW x, priv t (rectW x))) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show (rectW a, priv t (rectW a)) :: mapPH t (l.map rectW) = _
    rw [ih]
    rfl

/-- cells in at least two private hulls. -/
def twH (l : List (ℕ × ℕ)) : ℕ → ℕ → ℕ :=
  @List.rec (ℕ × ℕ) (fun _ => ℕ → ℕ → ℕ) (fun _ t => t)
    (fun p _ ih o t => ih (Nat.lor o p.2) (Nat.lor t (Nat.land o p.2))) l

def freeF (T2 : ℕ) (ps : List (ℕ × ℕ)) : ℕ :=
  @List.rec (ℕ × ℕ) (fun _ => ℕ) 0
    (fun p _ ih => @Bool.rec (fun _ => ℕ) ih (Nat.lor p.1 ih) (Nat.beq (Nat.land p.2 T2) 0)) ps

def confF (T2 : ℕ) (ps : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  @List.rec (ℕ × ℕ) (fun _ => List (ℕ × ℕ)) []
    (fun p _ ih => @Bool.rec (fun _ => List (ℕ × ℕ)) (p :: ih) ih (Nat.beq (Nat.land p.2 T2) 0)) ps

theorem confF_eq (T2 : ℕ) (ps : List (ℕ × ℕ)) :
    confF T2 ps = ps.filter (fun p => !(Nat.beq (Nat.land p.2 T2) 0)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    show @Bool.rec (fun _ => List (ℕ × ℕ)) (p :: confF T2 ps) (confF T2 ps)
      (Nat.beq (Nat.land p.2 T2) 0) = _
    rw [ih, List.filter_cons]
    cases Nat.beq (Nat.land p.2 T2) 0 <;> rfl

theorem freeF_tb (T2 q : ℕ) : ∀ ps : List (ℕ × ℕ), ∀ p ∈ ps, Nat.beq (Nat.land p.2 T2) 0 = true →
    p.1.testBit q = true → (freeF T2 ps).testBit q = true := by
  intro ps
  induction ps with
  | nil => intro p hp; simp at hp
  | cons b ps ih =>
    intro p hp hf hq
    show (@Bool.rec (fun _ => ℕ) (freeF T2 ps) (Nat.lor b.1 (freeF T2 ps))
      (Nat.beq (Nat.land b.2 T2) 0)).testBit q = true
    rcases List.mem_cons.mp hp with hpb | hp
    · rw [← hpb, hf]
      show (Nat.lor p.1 (freeF T2 ps)).testBit q = true
      rw [tb_lor, hq]
      rfl
    · have h1 := ih p hp hf hq
      cases Nat.beq (Nat.land b.2 T2) 0
      · exact h1
      · show (Nat.lor b.1 (freeF T2 ps)).testBit q = true
        rw [tb_lor, h1]
        simp

def replF (K : ℕ) : List (ℕ × ℕ × ℕ) :=
  @Nat.rec (fun _ => List (ℕ × ℕ × ℕ)) [] (fun _ ih => (0, 0, 0) :: ih) K

theorem replF_eq (K : ℕ) : replF K = List.replicate K (0, 0, 0) := by
  induction K with
  | zero => rfl
  | succ K ih => show (0, 0, 0) :: replF K = _; rw [ih]; rfl

theorem hull_zero : hull 0 = 0 := by decide +kernel

/-- the labelling search on the conflict items `vs` (any order). -/
def classGoF (K T2 : ℕ) (ps vs : List (ℕ × ℕ)) : Bool := goF (freeF T2 ps) vs 0 (replF K)

theorem classGoF_sound {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop}
    (hM : MS l j Env c PiM) (hnd : l.Nodup) (K T2 : ℕ) (hK : j ≤ K) (vs : List (ℕ × ℕ))
    (hp : vs.Perm (confF T2 (mapPH (tw (l.map rectW) 0 0) (l.map rectW)))) :
    classGoF K T2 (mapPH (tw (l.map rectW) 0 0) (l.map rectW)) vs = true := by
  unfold classGoF
  rw [mapPH_eq] at hp ⊢
  rw [confF_eq, List.filter_map] at hp
  have hex : ∃ ws : List ℕ,
      vs = ws.map (fun x => (rectW x, priv (tw (l.map rectW) 0 0) (rectW x))) ∧ ws.Perm
      (l.filter ((fun p : ℕ × ℕ => !(Nat.beq (Nat.land p.2 T2) 0)) ∘
        (fun x => (rectW x, priv (tw (l.map rectW) 0 0) (rectW x))))) := by
    have e := congrFun (congrFun (List.eq_map_comp_perm
      (fun x => (rectW x, priv (tw (l.map rectW) 0 0) (rectW x)))) vs)
      (l.filter ((fun p : ℕ × ℕ => !(Nat.beq (Nat.land p.2 T2) 0)) ∘
        (fun x => (rectW x, priv (tw (l.map rectW) 0 0) (rectW x)))))
    exact Eq.mpr e hp
  obtain ⟨ws, rfl, hws⟩ := hex
  refine goF_sound hM _ _ hM.priv_env ws 0 _ (fun _ => False) ?_
    (hws.nodup_iff.mpr (hnd.filter _)) ?_ ?_ ?_ ?_
  · intro x hx
    exact ⟨List.mem_of_mem_filter (hws.mem_iff.mp hx), fun h => h⟩
  · intro y hy _ hyw q hq
    have hf : Nat.beq (Nat.land (priv (tw (l.map rectW) 0 0) (rectW y)) T2) 0 = true := by
      cases hb : Nat.beq (Nat.land (priv (tw (l.map rectW) 0 0) (rectW y)) T2) 0
      · exfalso
        apply hyw
        rw [hws.mem_iff, List.mem_filter]
        refine ⟨hy, ?_⟩
        show (!(Nat.beq (Nat.land (priv (tw (l.map rectW) 0 0) (rectW y)) T2) 0)) = true
        rw [hb]
        rfl
      · rfl
    exact freeF_tb T2 q _ (rectW y, priv (tw (l.map rectW) 0 0) (rectW y))
      (List.mem_map.mpr ⟨y, hy, rfl⟩) hf hq
  · intro q hq
    rw [Nat.zero_testBit] at hq
    exact Bool.noConfusion hq
  · intro p T ht
    rw [replF_eq] at ht
    have hU : T = (0, 0, 0) := (List.mem_replicate.mp (List.mem_of_getElem? ht)).2
    rw [hU]
    refine ⟨⟨fun q hq => ?_, fun y _ hd => hd.elim⟩, hull_zero.symm⟩
    have hq' : (0 : ℕ).testBit q = true := hq
    rw [Nat.zero_testBit] at hq'
    exact Bool.noConfusion hq'
  · intro x hx
    rw [replF_eq, List.length_replicate]
    exact le_trans (hM.lab x hx) hK

-- static vertex order: repeatedly take the item with the most neighbours among the items already
-- taken (ties: first in the list).  Entries are (item, count).

def pickF (l : List ((ℕ × ℕ) × ℕ)) : (ℕ × ℕ) × ℕ → ((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ) :=
  @List.rec ((ℕ × ℕ) × ℕ) (fun _ => (ℕ × ℕ) × ℕ → ((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ))
    (fun x => (x, []))
    (fun y _ ih x => @Bool.rec (fun _ => ((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ))
      ((ih x).1, y :: (ih x).2) ((ih y).1, x :: (ih y).2) (Nat.blt x.2 y.2)) l

theorem pickF_perm : ∀ (l : List ((ℕ × ℕ) × ℕ)) (x : (ℕ × ℕ) × ℕ),
    ((pickF l x).1 :: (pickF l x).2).Perm (x :: l) := by
  intro l
  induction l with
  | nil => intro x; exact List.Perm.refl _
  | cons y l ih =>
    intro x
    have e : pickF (y :: l) x = @Bool.rec (fun _ => ((ℕ × ℕ) × ℕ) × List ((ℕ × ℕ) × ℕ))
      ((pickF l x).1, y :: (pickF l x).2) ((pickF l y).1, x :: (pickF l y).2)
      (Nat.blt x.2 y.2) := rfl
    rw [e]
    cases Nat.blt x.2 y.2
    · exact (List.Perm.swap y _ _).trans ((List.Perm.cons y (ih x)).trans (List.Perm.swap x y l))
    · exact (List.Perm.swap x _ _).trans (List.Perm.cons x (ih y))

/-- one more neighbour for the entries whose hull meets `h`. -/
def bumpF (h : ℕ) (l : List ((ℕ × ℕ) × ℕ)) : List ((ℕ × ℕ) × ℕ) :=
  @List.rec ((ℕ × ℕ) × ℕ) (fun _ => List ((ℕ × ℕ) × ℕ)) []
    (fun y _ ih => (y.1, @Bool.rec (fun _ => ℕ) (Nat.succ y.2) y.2
      (Nat.beq (Nat.land y.1.2 h) 0)) :: ih) l

theorem bumpF_fst (h : ℕ) (l : List ((ℕ × ℕ) × ℕ)) :
    (bumpF h l).map Prod.fst = l.map Prod.fst := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    show y.1 :: (bumpF h l).map Prod.fst = y.1 :: l.map Prod.fst
    rw [ih]

def sortF (n : ℕ) : List ((ℕ × ℕ) × ℕ) → List (ℕ × ℕ) :=
  @Nat.rec (fun _ => List ((ℕ × ℕ) × ℕ) → List (ℕ × ℕ)) (fun _ => [])
    (fun _ ih l => @List.rec ((ℕ × ℕ) × ℕ) (fun _ => List (ℕ × ℕ)) []
      (fun x tl _ => (pickF tl x).1.1 :: ih (bumpF (pickF tl x).1.1.2 (pickF tl x).2)) l) n

theorem sortF_perm : ∀ (n : ℕ) (l : List ((ℕ × ℕ) × ℕ)), l.length ≤ n →
    (sortF n l).Perm (l.map Prod.fst) := by
  intro n
  induction n with
  | zero =>
    intro l hl
    cases l with
    | nil => exact List.Perm.refl _
    | cons x tl => rw [List.length_cons] at hl; omega
  | succ n ih =>
    intro l hl
    cases l with
    | nil => exact List.Perm.refl _
    | cons x tl =>
      show ((pickF tl x).1.1 :: sortF n (bumpF (pickF tl x).1.1.2 (pickF tl x).2)).Perm
        (x.1 :: tl.map Prod.fst)
      have hp := pickF_perm tl x
      have hlen := hp.length_eq
      rw [List.length_cons, List.length_cons] at hlen
      rw [List.length_cons] at hl
      have hl2 : (bumpF (pickF tl x).1.1.2 (pickF tl x).2).length ≤ n := by
        have e := congrArg List.length (bumpF_fst (pickF tl x).1.1.2 (pickF tl x).2)
        rw [List.length_map, List.length_map] at e
        omega
      have h1 := ih _ hl2
      rw [bumpF_fst] at h1
      exact (List.Perm.cons _ h1).trans (hp.map Prod.fst)

def tagF (l : List (ℕ × ℕ)) : List ((ℕ × ℕ) × ℕ) :=
  @List.rec (ℕ × ℕ) (fun _ => List ((ℕ × ℕ) × ℕ)) [] (fun p _ ih => (p, 0) :: ih) l

theorem tagF_fst (l : List (ℕ × ℕ)) : (tagF l).map Prod.fst = l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    show p :: (tagF l).map Prod.fst = p :: l
    rw [ih]

def lenI (l : List (ℕ × ℕ)) : ℕ := @List.rec (ℕ × ℕ) (fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) l

theorem lenI_eq (l : List (ℕ × ℕ)) : lenI l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => show Nat.succ (lenI l) = _; rw [ih]; rfl

def ordF (vs : List (ℕ × ℕ)) : List (ℕ × ℕ) := sortF (lenI vs) (tagF vs)

theorem ordF_perm (vs : List (ℕ × ℕ)) : (ordF vs).Perm vs := by
  have h := sortF_perm (lenI vs) (tagF vs) (by
    have e := congrArg List.length (tagF_fst vs)
    rw [List.length_map] at e
    rw [lenI_eq]
    omega)
  rw [tagF_fst] at h
  exact h

-- the rule

/-- the labelling search with `K ≥ 1` spare keeps (sound for every `K`). -/
def classGF (K t : ℕ) (as : List ℕ) : Bool :=
  (fun ps => (fun T2 => goF (freeF T2 ps) (ordF (confF T2 ps)) 0 (replF K)) (twH ps 0 0))
    (mapPH t as)

/-- THE FAST CLASS RULE: tight states by the one-round rectangle test, the others by the
labelling search. -/
def classF (l : List ℕ) (k : ℕ) : Bool :=
  (fun as => (fun t => @Bool.rec (fun _ => Bool)
      (classGF (Nat.sub (Nat.succ k) (len' l)) t as) (hullsOK' t as 0)
      (Nat.beq (len' l) (Nat.succ k))) (tw' as 0 0)) (mapW' l)

theorem classGF_ok {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hR : Reach m l.toFinset k) :
    classGF (Nat.sub (Nat.succ k) (len' l)) (tw' (mapW' l) 0 0) (mapW' l) = true := by
  obtain ⟨j, f, env, c, Pi, hK, hj⟩ := hR.ks
  rw [List.toFinset_card_of_nodup hnd] at hj
  rw [mapW'_eq, tw'_eq, len'_eq]
  show classGoF (Nat.sub (Nat.succ k) l.length)
    (twH (mapPH (tw (l.map rectW) 0 0) (l.map rectW)) 0 0)
    (mapPH (tw (l.map rectW) 0 0) (l.map rectW))
    (ordF (confF (twH (mapPH (tw (l.map rectW) 0 0) (l.map rectW)) 0 0)
      (mapPH (tw (l.map rectW) 0 0) (l.map rectW)))) = true
  exact classGoF_sound hK.toMS hnd _ _ (by
    show j ≤ (k + 1) - l.length
    omega) _ (ordF_perm _)

theorem classF_ok (m : Bool) : PruneOK m classF := by
  intro l k hnd hR
  have hgen := classGF_ok hnd hR
  have hr : bor (bnot (Nat.beq (len' l) (Nat.succ k)))
      (hullsOK' (tw' (mapW' l) 0 0) (mapW' l) 0) = true := rectP1'_ok m l k hnd hR
  show @Bool.rec (fun _ => Bool)
      (classGF (Nat.sub (Nat.succ k) (len' l)) (tw' (mapW' l) 0 0) (mapW' l))
      (hullsOK' (tw' (mapW' l) 0 0) (mapW' l) 0) (Nat.beq (len' l) (Nat.succ k)) = true
  cases hb : Nat.beq (len' l) (Nat.succ k)
  · exact hgen
  · rw [hb] at hr
    exact hr
