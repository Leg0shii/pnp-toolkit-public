-- ===== an independent, fully verified implementation of the class rule (names end in R) =====

-- the computable class rule: branch and bound over the labels of the conflict words

/-- class `n` (list position `n - 1`): `UQ.1` = union of the private hulls of its words,
`UQ.2` = union of their rectangles.  Every class hull must be covered by `acc` (free and
unlabelled words) and the classes up to it. -/
def chk (acc : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | UQ :: st => Nat.beq (Nat.land (hull UQ.1) (Nat.lor acc UQ.2)) (hull UQ.1) &&
      chk (Nat.lor acc UQ.2) st

/-- try the positive labels `n, n - 1, ..., 1` for a word with private hull `h` and rectangle `a`. -/
def tryN (h a b : ℕ) (rec : List (ℕ × ℕ) → Bool) (st : List (ℕ × ℕ)) : ℕ → Bool
  | 0 => false
  | t + 1 => (Nat.beq (Nat.land (st.getD t (0, 0)).1 h) 0 &&
      (chk b (st.set t (Nat.lor (st.getD t (0, 0)).1 h, Nat.lor (st.getD t (0, 0)).2 a)) &&
        rec (st.set t (Nat.lor (st.getD t (0, 0)).1 h, Nat.lor (st.getD t (0, 0)).2 a)))) ||
      tryN h a b rec st t

/-- label the conflict words one at a time (`U0`: union of the hulls with label 0). -/
def goR (t base : ℕ) : List ℕ → ℕ → List (ℕ × ℕ) → Bool
  | [], _, _ => true
  | a :: vs, U0, st =>
    (Nat.beq (Nat.land U0 (priv t a)) 0 &&
      (chk (Nat.lor base (orL vs)) st && goR t base vs (Nat.lor U0 (priv t a)) st)) ||
    tryN (priv t a) a (Nat.lor base (orL vs)) (goR t base vs U0) st st.length

/-- a word is free when its private hull meets no other private hull (`T2`: cells in two hulls). -/
def isFree (T2 t a : ℕ) : Bool := Nat.beq (Nat.land (priv t a) T2) 0

def freeOr (T2 t : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => cond (isFree T2 t a) (Nat.lor a (freeOr T2 t l)) (freeOr T2 t l)

/-- the labelling search on the conflict words `vs` (in any order). -/
def classGoV (K t T2 : ℕ) (as vs : List ℕ) : Bool :=
  goR t (freeOr T2 t as) vs 0 (List.replicate K (0, 0))

def classGo (K t T2 : ℕ) (as : List ℕ) : Bool :=
  classGoV K t T2 as (as.filter (fun a => !(isFree T2 t a)))

/-- the class rule with `K` spare reads on the rectangle masks `as`. -/
def classOK (K : ℕ) (as : List ℕ) : Bool :=
  classGo K (tw as 0 0) (tw (as.map (priv (tw as 0 0))) 0 0) as

/-- prune test: class rule with `K = k + 1 - |l|`. -/
def classR (l : List ℕ) (k : ℕ) : Bool := classOK (Nat.sub (Nat.succ k) l.length) (l.map rectW)

/-- invariant of class `n` when the words in `Dn` are labelled. -/
def Cls (l : List ℕ) (Env : ℕ → ℕ → Prop) (c : ℕ → ℕ) (Dn : ℕ → Prop) (n U Q : ℕ) : Prop :=
  (∀ q, U.testBit q = true → ∃ y ∈ l, Dn y ∧ c y = n ∧ Env y q) ∧
  (∀ y ∈ l, Dn y → c y = n → ∀ q, (rectW y).testBit q = true → Q.testBit q = true)

theorem cls_mono {l : List ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {Dn Dn' : ℕ → Prop} {n U Q : ℕ}
    (h1 : ∀ y, Dn y → Dn' y) (h2 : ∀ y ∈ l, Dn' y → ¬ Dn y → c y ≠ n) (h : Cls l Env c Dn n U Q) :
    Cls l Env c Dn' n U Q := by
  refine ⟨fun q hq => ?_, fun y hy hd hc q hq => ?_⟩
  · obtain ⟨y, hy, hd, hc, he⟩ := h.1 q hq
    exact ⟨y, hy, h1 y hd, hc, he⟩
  · by_cases hd' : Dn y
    · exact h.2 y hy hd' hc q hq
    · exact absurd hc (h2 y hy hd hd')

theorem chk_sound {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop}
    (hM : MS l j Env c PiM) (Dn : ℕ → Prop) : ∀ (st : List (ℕ × ℕ)) (n acc : ℕ), 1 ≤ n →
    (∀ t UQ, st[t]? = some UQ → Cls l Env c Dn (n + t) UQ.1 UQ.2) →
    (∀ y ∈ l, (¬ Dn y ∨ (1 ≤ c y ∧ c y < n)) → ∀ q, (rectW y).testBit q = true →
      acc.testBit q = true) →
    chk acc st = true := by
  intro st
  induction st with
  | nil => intros; rfl
  | cons UQ st ih =>
    intro n acc hn hst hacc
    have hc : Cls l Env c Dn n UQ.1 UQ.2 := hst 0 UQ (by simp)
    have hacc' : ∀ y ∈ l, (¬ Dn y ∨ (1 ≤ c y ∧ c y < n + 1)) → ∀ q, (rectW y).testBit q = true →
        (Nat.lor acc UQ.2).testBit q = true := by
      intro y hy hcase q hq
      rw [tb_lor, Bool.or_eq_true]
      by_cases hd : Dn y
      · by_cases hcn : c y = n
        · exact Or.inr (hc.2 y hy hd hcn q hq)
        · rcases hcase with h | h
          · exact absurd hd h
          · exact Or.inl (hacc y hy (Or.inr ⟨h.1, by omega⟩) q hq)
      · exact Or.inl (hacc y hy (Or.inl hd) q hq)
    have e1 : Nat.land (hull UQ.1) (Nat.lor acc UQ.2) = hull UQ.1 := by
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
      exact hacc' y hy (Or.inr ⟨h4, by omega⟩) q h6
    have e2 := ih (n + 1) (Nat.lor acc UQ.2) (by omega) (fun t UQ' ht => by
      have h7 := hst (t + 1) UQ' (by simpa using ht)
      have e : n + (t + 1) = n + 1 + t := by omega
      rw [e] at h7
      exact h7) hacc'
    show (Nat.beq (Nat.land (hull UQ.1) (Nat.lor acc UQ.2)) (hull UQ.1) &&
      chk (Nat.lor acc UQ.2) st) = true
    rw [e1, e2, Nat.beq_refl]
    rfl

theorem tryN_of (h a b : ℕ) (rec : List (ℕ × ℕ) → Bool) (st : List (ℕ × ℕ)) (t0 : ℕ)
    (h1 : Nat.beq (Nat.land (st.getD t0 (0, 0)).1 h) 0 = true)
    (h2 : chk b (st.set t0 (Nat.lor (st.getD t0 (0, 0)).1 h, Nat.lor (st.getD t0 (0, 0)).2 a)) = true)
    (h3 : rec (st.set t0 (Nat.lor (st.getD t0 (0, 0)).1 h, Nat.lor (st.getD t0 (0, 0)).2 a)) = true) :
    ∀ n, t0 < n → tryN h a b rec st n = true := by
  intro n
  induction n with
  | zero => intro hlt; omega
  | succ n ih =>
    intro hlt
    by_cases htn : t0 = n
    · rw [htn] at h1 h2 h3
      show ((Nat.beq (Nat.land (st.getD n (0, 0)).1 h) 0 &&
        (chk b (st.set n (Nat.lor (st.getD n (0, 0)).1 h, Nat.lor (st.getD n (0, 0)).2 a)) &&
          rec (st.set n (Nat.lor (st.getD n (0, 0)).1 h, Nat.lor (st.getD n (0, 0)).2 a)))) ||
        tryN h a b rec st n) = true
      rw [h1, h2, h3]
      rfl
    · show ((Nat.beq (Nat.land (st.getD n (0, 0)).1 h) 0 &&
        (chk b (st.set n (Nat.lor (st.getD n (0, 0)).1 h, Nat.lor (st.getD n (0, 0)).2 a)) &&
          rec (st.set n (Nat.lor (st.getD n (0, 0)).1 h, Nat.lor (st.getD n (0, 0)).2 a)))) ||
        tryN h a b rec st n) = true
      rw [ih (by omega), Bool.or_true]

theorem goR_sound {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop}
    (hM : MS l j Env c PiM) (t base : ℕ)
    (HH : ∀ y ∈ l, ∀ q, (priv t (rectW y)).testBit q = true → Env y q) :
    ∀ (ws : List ℕ) (U0 : ℕ) (st : List (ℕ × ℕ)) (Dn : ℕ → Prop),
    (∀ x ∈ ws, x ∈ l ∧ ¬ Dn x) → ws.Nodup →
    (∀ y ∈ l, ¬ Dn y → y ∉ ws → ∀ q, (rectW y).testBit q = true → base.testBit q = true) →
    (∀ q, U0.testBit q = true → ∃ y ∈ l, Dn y ∧ c y = 0 ∧ Env y q) →
    (∀ p UQ, st[p]? = some UQ → Cls l Env c Dn (1 + p) UQ.1 UQ.2) →
    (∀ x ∈ l, c x ≤ st.length) →
    goR t base (ws.map rectW) U0 st = true := by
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
    have hb : ∀ y ∈ l, ¬ (Dn y ∨ y = x) → ∀ q, (rectW y).testBit q = true →
        (Nat.lor base (orL (ws.map rectW))).testBit q = true := by
      intro y hy hd q hq
      rw [tb_lor, Bool.or_eq_true]
      by_cases hyw : y ∈ ws
      · exact Or.inr (orL_tb' q _ (rectW y) (List.mem_map.mpr ⟨y, hyw, rfl⟩) hq)
      · exact Or.inl (hbase' y hy hd hyw q hq)
    show ((Nat.beq (Nat.land U0 (priv t (rectW x))) 0 &&
        (chk (Nat.lor base (orL (ws.map rectW))) st &&
          goR t base (ws.map rectW) (Nat.lor U0 (priv t (rectW x))) st)) ||
      tryN (priv t (rectW x)) (rectW x) (Nat.lor base (orL (ws.map rectW)))
        (goR t base (ws.map rectW) U0) st st.length) = true
    by_cases hc0 : c x = 0
    · have hst' : ∀ p UQ, st[p]? = some UQ → Cls l Env c (fun y => Dn y ∨ y = x) (1 + p) UQ.1 UQ.2 :=
        fun p UQ ht => cls_mono hmono (fun y _ hd hnd => by
          rcases hd with h | h
          · exact absurd h hnd
          · rw [h]; omega) (hst p UQ ht)
      have e1 : Nat.land U0 (priv t (rectW x)) = 0 := by
        apply land_disj
        intro q h1 h2
        obtain ⟨y, hy, hd, hc, he⟩ := hU0 q h1
        have hyx : y ≠ x := fun h => hxD (h ▸ hd)
        exact hM.s1 y hy x hxl hyx (hc.trans hc0.symm) q he (HH x hxl q h2)
      have e2 := chk_sound hM (fun y => Dn y ∨ y = x) st 1 (Nat.lor base (orL (ws.map rectW)))
        le_rfl hst' (fun y hy hcase q hq => by
          rcases hcase with h | h
          · exact hb y hy h q hq
          · omega)
      have e3 := ih (Nat.lor U0 (priv t (rectW x))) st (fun y => Dn y ∨ y = x) hws' hnd' hbase'
        (fun q hq => by
          rw [tb_lor, Bool.or_eq_true] at hq
          rcases hq with hq | hq
          · obtain ⟨y, hy, hd, hc, he⟩ := hU0 q hq
            exact ⟨y, hy, Or.inl hd, hc, he⟩
          · exact ⟨x, hxl, Or.inr rfl, hc0, HH x hxl q hq⟩) hst' hlab
      rw [e1, e2, e3]
      rfl
    · have hlen := hlab x hxl
      have ht0 : c x - 1 < st.length := by omega
      have hUQ : st[c x - 1]? = some st[c x - 1] := List.getElem?_eq_getElem ht0
      have hget : st.getD (c x - 1) (0, 0) = st[c x - 1] := by
        rw [List.getD_eq_getElem?_getD, hUQ]; rfl
      have hcls := hst (c x - 1) _ hUQ
      have ecx : 1 + (c x - 1) = c x := by omega
      rw [ecx] at hcls
      have hst' : ∀ p UQ, (st.set (c x - 1) (Nat.lor (st.getD (c x - 1) (0, 0)).1 (priv t (rectW x)),
          Nat.lor (st.getD (c x - 1) (0, 0)).2 (rectW x)))[p]? = some UQ →
          Cls l Env c (fun y => Dn y ∨ y = x) (1 + p) UQ.1 UQ.2 := by
        intro t' UQ ht
        by_cases htt : t' = c x - 1
        · rw [htt, List.getElem?_set_self ht0] at ht
          rw [← Option.some.inj ht, htt, ecx, hget]
          refine ⟨fun q hq => ?_, fun y hy hd hc q hq => ?_⟩
          · rw [tb_lor, Bool.or_eq_true] at hq
            rcases hq with hq | hq
            · obtain ⟨y, hy, hd, hc, he⟩ := hcls.1 q hq
              exact ⟨y, hy, Or.inl hd, hc, he⟩
            · exact ⟨x, hxl, Or.inr rfl, rfl, HH x hxl q hq⟩
          · rw [tb_lor, Bool.or_eq_true]
            rcases hd with hd | hd
            · exact Or.inl (hcls.2 y hy hd hc q hq)
            · rw [hd] at hq; exact Or.inr hq
        · rw [List.getElem?_set_ne (fun h => htt h.symm)] at ht
          exact cls_mono hmono (fun y _ hd hnd => by
            rcases hd with h | h
            · exact absurd h hnd
            · rw [h]; omega) (hst t' UQ ht)
      apply (Bool.or_eq_true _ _).mpr
      right
      refine tryN_of _ _ _ _ st (c x - 1) ?_ ?_ ?_ st.length ht0
      · have e1 : Nat.land (st.getD (c x - 1) (0, 0)).1 (priv t (rectW x)) = 0 := by
          apply land_disj
          intro q h1 h2
          rw [hget] at h1
          obtain ⟨y, hy, hd, hc, he⟩ := hcls.1 q h1
          have hyx : y ≠ x := fun h => hxD (h ▸ hd)
          exact hM.s1 y hy x hxl hyx hc q he (HH x hxl q h2)
        rw [e1]
        rfl
      · exact chk_sound hM (fun y => Dn y ∨ y = x) _ 1 (Nat.lor base (orL (ws.map rectW)))
          le_rfl hst' (fun y hy hcase q hq => by
            rcases hcase with h | h
            · exact hb y hy h q hq
            · omega)
      · exact ih U0 _ (fun y => Dn y ∨ y = x) hws' hnd' hbase'
          (fun q hq => by
            obtain ⟨y, hy, hd, hc, he⟩ := hU0 q hq
            exact ⟨y, hy, Or.inl hd, hc, he⟩) hst' (fun y hy => by
            rw [List.length_set]; exact hlab y hy)

theorem freeOr_tb (T2 t q : ℕ) : ∀ as : List ℕ, ∀ a ∈ as, isFree T2 t a = true →
    a.testBit q = true → (freeOr T2 t as).testBit q = true := by
  intro as
  induction as with
  | nil => intro a ha; simp at ha
  | cons b as ih =>
    intro a ha hf hq
    unfold freeOr
    rcases List.mem_cons.mp ha with hab | ha
    · rw [← hab, hf]
      show (Nat.lor a (freeOr T2 t as)).testBit q = true
      rw [tb_lor, hq]; rfl
    · have h1 := ih a ha hf hq
      cases isFree T2 t b
      · exact h1
      · show (Nat.lor b (freeOr T2 t as)).testBit q = true
        rw [tb_lor, h1]; simp

/-- **Lemma B** for the computable rule: any choice of `T2` (i.e. of the free words) and any order
`vs` of the conflict words is sound. -/
theorem classGoV_sound {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop}
    (hM : MS l j Env c PiM) (hnd : l.Nodup) (K T2 : ℕ) (hK : j ≤ K) (vs : List ℕ)
    (hp : vs.Perm ((l.map rectW).filter (fun a => !(isFree T2 (tw (l.map rectW) 0 0) a)))) :
    classGoV K (tw (l.map rectW) 0 0) T2 (l.map rectW) vs = true := by
  unfold classGoV
  rw [List.filter_map] at hp
  have hex : ∃ ws : List ℕ, vs = ws.map rectW ∧ ws.Perm
      (l.filter ((fun a => !(isFree T2 (tw (l.map rectW) 0 0) a)) ∘ rectW)) := by
    have e := congrFun (congrFun (List.eq_map_comp_perm rectW) vs)
      (l.filter ((fun a => !(isFree T2 (tw (l.map rectW) 0 0) a)) ∘ rectW))
    exact Eq.mpr e hp
  obtain ⟨ws, rfl, hws⟩ := hex
  refine goR_sound hM _ _ hM.priv_env ws 0 _ (fun _ => False) ?_
    (hws.nodup_iff.mpr (hnd.filter _)) ?_ ?_ ?_ ?_
  · intro x hx
    exact ⟨List.mem_of_mem_filter (hws.mem_iff.mp hx), fun h => h⟩
  · intro y hy _ hyw q hq
    have hf : isFree T2 (tw (l.map rectW) 0 0) (rectW y) = true := by
      by_contra hne
      apply hyw
      rw [hws.mem_iff, List.mem_filter]
      refine ⟨hy, ?_⟩
      simpa using hne
    exact freeOr_tb T2 _ q _ (rectW y) (List.mem_map.mpr ⟨y, hy, rfl⟩) hf hq
  · intro q hq
    rw [Nat.zero_testBit] at hq
    exact Bool.noConfusion hq
  · intro p UQ ht
    have hU : UQ = (0, 0) := (List.mem_replicate.mp (List.mem_of_getElem? ht)).2
    rw [hU]
    refine ⟨fun q hq => ?_, fun y _ hd => hd.elim⟩
    rw [Nat.zero_testBit] at hq
    exact Bool.noConfusion hq
  · intro x hx
    rw [List.length_replicate]
    exact le_trans (hM.lab x hx) hK

theorem classGo_sound {l : List ℕ} {j : ℕ} {Env : ℕ → ℕ → Prop} {c : ℕ → ℕ} {PiM : ℕ → ℕ → Prop}
    (hM : MS l j Env c PiM) (hnd : l.Nodup) (K T2 : ℕ) (hK : j ≤ K) :
    classGo K (tw (l.map rectW) 0 0) T2 (l.map rectW) = true :=
  classGoV_sound hM hnd K T2 hK _ (List.Perm.refl _)

theorem classR_ok (m : Bool) : PruneOK m classR := by
  intro l k hnd hR
  obtain ⟨j, f, env, c, Pi, hK, hj⟩ := hR.ks
  rw [List.toFinset_card_of_nodup hnd] at hj
  unfold classR classOK
  exact classGo_sound hK.toMS hnd _ _ (by
    show j ≤ (k + 1) - l.length
    omega)

/-- the class rule with a caller-chosen order `ord t T2 vs` of the conflict words `vs`. -/
def classRO (ord : ℕ → ℕ → List ℕ → List ℕ) (l : List ℕ) (k : ℕ) : Bool :=
  classGoV (Nat.sub (Nat.succ k) l.length) (tw (l.map rectW) 0 0)
    (tw ((l.map rectW).map (priv (tw (l.map rectW) 0 0))) 0 0) (l.map rectW)
    (ord (tw (l.map rectW) 0 0) (tw ((l.map rectW).map (priv (tw (l.map rectW) 0 0))) 0 0)
      ((l.map rectW).filter (fun a => !(isFree (tw ((l.map rectW).map (priv (tw (l.map rectW) 0 0))) 0 0)
        (tw (l.map rectW) 0 0) a))))

theorem classRO_ok (ord : ℕ → ℕ → List ℕ → List ℕ)
    (hord : ∀ (t T2 : ℕ) (vs : List ℕ), (ord t T2 vs).Perm vs) (m : Bool) :
    PruneOK m (classRO ord) := by
  intro l k hnd hR
  obtain ⟨j, f, env, c, Pi, hK, hj⟩ := hR.ks
  rw [List.toFinset_card_of_nodup hnd] at hj
  unfold classRO
  exact classGoV_sound hK.toMS hnd _ _ (by
    show j ≤ (k + 1) - l.length
    omega) _ (hord _ _ _)

-- kernel-friendly form of the class rule (raw recursors)

def chk' (st : List (ℕ × ℕ)) : ℕ → Bool :=
  @List.rec (ℕ × ℕ) (fun _ => ℕ → Bool) (fun _ => true)
    (fun UQ _ ih acc => band (Nat.beq (Nat.land (hull UQ.1) (Nat.lor acc UQ.2)) (hull UQ.1))
      (ih (Nat.lor acc UQ.2))) st

theorem chk'_eq (st : List (ℕ × ℕ)) : ∀ acc : ℕ, chk' st acc = chk acc st := by
  induction st with
  | nil => intro acc; rfl
  | cons UQ st ih =>
    intro acc
    show band (Nat.beq (Nat.land (hull UQ.1) (Nat.lor acc UQ.2)) (hull UQ.1))
      (chk' st (Nat.lor acc UQ.2)) =
      (Nat.beq (Nat.land (hull UQ.1) (Nat.lor acc UQ.2)) (hull UQ.1) && chk (Nat.lor acc UQ.2) st)
    rw [ih, band_eq]

def getP (st : List (ℕ × ℕ)) : ℕ → ℕ × ℕ :=
  @List.rec (ℕ × ℕ) (fun _ => ℕ → ℕ × ℕ) (fun _ => (0, 0))
    (fun a _ ih t => @Nat.rec (fun _ => ℕ × ℕ) a (fun t' _ => ih t') t) st

theorem getP_eq (st : List (ℕ × ℕ)) : ∀ t : ℕ, getP st t = st.getD t (0, 0) := by
  induction st with
  | nil => intro t; simp [getP]
  | cons a st ih =>
    intro t
    cases t with
    | zero => simp [getP]
    | succ t =>
      show getP st t = (a :: st).getD (t + 1) (0, 0)
      rw [ih]; simp

def setP (st : List (ℕ × ℕ)) : ℕ → ℕ × ℕ → List (ℕ × ℕ) :=
  @List.rec (ℕ × ℕ) (fun _ => ℕ → ℕ × ℕ → List (ℕ × ℕ)) (fun _ _ => [])
    (fun a tl ih t v => @Nat.rec (fun _ => List (ℕ × ℕ)) (v :: tl) (fun t' _ => a :: ih t' v) t) st

theorem setP_eq (st : List (ℕ × ℕ)) : ∀ (t : ℕ) (v : ℕ × ℕ), setP st t v = st.set t v := by
  induction st with
  | nil => intro t v; simp [setP]
  | cons a st ih =>
    intro t v
    cases t with
    | zero => simp [setP]
    | succ t =>
      show a :: setP st t v = (a :: st).set (t + 1) v
      rw [ih]; simp

def tryN' (h a b : ℕ) (rec : List (ℕ × ℕ) → Bool) (st : List (ℕ × ℕ)) (n : ℕ) : Bool :=
  @Nat.rec (fun _ => Bool) false
    (fun t ih => bor (band (Nat.beq (Nat.land (getP st t).1 h) 0)
      ((fun st' => band (chk' st' b) (rec st'))
        (setP st t (Nat.lor (getP st t).1 h, Nat.lor (getP st t).2 a)))) ih) n

theorem tryN'_eq (h a b : ℕ) (rec : List (ℕ × ℕ) → Bool) (st : List (ℕ × ℕ)) :
    ∀ n : ℕ, tryN' h a b rec st n = tryN h a b rec st n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show bor (band (Nat.beq (Nat.land (getP st n).1 h) 0)
      (band (chk' (setP st n (Nat.lor (getP st n).1 h, Nat.lor (getP st n).2 a)) b)
        (rec (setP st n (Nat.lor (getP st n).1 h, Nat.lor (getP st n).2 a)))))
      (tryN' h a b rec st n) =
      ((Nat.beq (Nat.land (st.getD n (0, 0)).1 h) 0 &&
        (chk b (st.set n (Nat.lor (st.getD n (0, 0)).1 h, Nat.lor (st.getD n (0, 0)).2 a)) &&
          rec (st.set n (Nat.lor (st.getD n (0, 0)).1 h, Nat.lor (st.getD n (0, 0)).2 a)))) ||
        tryN h a b rec st n)
    rw [ih, getP_eq, setP_eq, chk'_eq, bor_eq, band_eq, band_eq]

def orL' (l : List ℕ) : ℕ := @List.rec ℕ (fun _ => ℕ) 0 (fun a _ ih => Nat.lor a ih) l

theorem orL'_eq (l : List ℕ) : orL' l = orL l := by
  induction l with
  | nil => rfl
  | cons a l ih => show Nat.lor a (orL' l) = Nat.lor a (orL l); rw [ih]

def lenP (l : List (ℕ × ℕ)) : ℕ :=
  @List.rec (ℕ × ℕ) (fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) l

theorem lenP_eq (l : List (ℕ × ℕ)) : lenP l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => show Nat.succ (lenP l) = _; rw [ih]; rfl

def goR' (t base : ℕ) (vs : List ℕ) : ℕ → List (ℕ × ℕ) → Bool :=
  @List.rec ℕ (fun _ => ℕ → List (ℕ × ℕ) → Bool) (fun _ _ => true)
    (fun a tl ih U0 st => (fun h b =>
      bor (band (Nat.beq (Nat.land U0 h) 0) (band (chk' st b) (ih (Nat.lor U0 h) st)))
        (tryN' h a b (ih U0) st (lenP st))) (priv t a) (Nat.lor base (orL' tl))) vs

theorem goR'_eq (t base : ℕ) (vs : List ℕ) : ∀ (U0 : ℕ) (st : List (ℕ × ℕ)),
    goR' t base vs U0 st = goR t base vs U0 st := by
  induction vs with
  | nil => intro U0 st; rfl
  | cons a vs ih =>
    intro U0 st
    have hrec : goR' t base vs U0 = goR t base vs U0 := funext (ih U0)
    show bor (band (Nat.beq (Nat.land U0 (priv t a)) 0)
      (band (chk' st (Nat.lor base (orL' vs))) (goR' t base vs (Nat.lor U0 (priv t a)) st)))
      (tryN' (priv t a) a (Nat.lor base (orL' vs)) (goR' t base vs U0) st (lenP st)) =
      ((Nat.beq (Nat.land U0 (priv t a)) 0 &&
        (chk (Nat.lor base (orL vs)) st && goR t base vs (Nat.lor U0 (priv t a)) st)) ||
      tryN (priv t a) a (Nat.lor base (orL vs)) (goR t base vs U0) st st.length)
    rw [hrec, ih, tryN'_eq, chk'_eq, orL'_eq, lenP_eq, bor_eq, band_eq, band_eq]

def freeOr' (T2 t : ℕ) (l : List ℕ) : ℕ :=
  @List.rec ℕ (fun _ => ℕ) 0
    (fun a _ ih => @Bool.rec (fun _ => ℕ) ih (Nat.lor a ih) (isFree T2 t a)) l

theorem freeOr'_eq (T2 t : ℕ) (l : List ℕ) : freeOr' T2 t l = freeOr T2 t l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show @Bool.rec (fun _ => ℕ) (freeOr' T2 t l) (Nat.lor a (freeOr' T2 t l)) (isFree T2 t a) =
      cond (isFree T2 t a) (Nat.lor a (freeOr T2 t l)) (freeOr T2 t l)
    rw [ih]
    cases isFree T2 t a <;> rfl

def conf' (T2 t : ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) []
    (fun a _ ih => @Bool.rec (fun _ => List ℕ) (a :: ih) ih (isFree T2 t a)) l

theorem conf'_eq (T2 t : ℕ) (l : List ℕ) :
    conf' T2 t l = l.filter (fun a => !(isFree T2 t a)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show @Bool.rec (fun _ => List ℕ) (a :: conf' T2 t l) (conf' T2 t l) (isFree T2 t a) = _
    rw [ih, List.filter_cons]
    cases isFree T2 t a <;> rfl

def mapPriv' (t : ℕ) (l : List ℕ) : List ℕ :=
  @List.rec ℕ (fun _ => List ℕ) [] (fun a _ ih => priv t a :: ih) l

theorem mapPriv'_eq (t : ℕ) (l : List ℕ) : mapPriv' t l = l.map (priv t) := by
  induction l with
  | nil => rfl
  | cons a l ih => show priv t a :: mapPriv' t l = priv t a :: l.map (priv t); rw [ih]

def repl' (K : ℕ) : List (ℕ × ℕ) :=
  @Nat.rec (fun _ => List (ℕ × ℕ)) [] (fun _ ih => (0, 0) :: ih) K

theorem repl'_eq (K : ℕ) : repl' K = List.replicate K (0, 0) := by
  induction K with
  | zero => rfl
  | succ K ih => show (0, 0) :: repl' K = _; rw [ih]; rfl

/-- `classR` in kernel-friendly form. -/
def classR' (l : List ℕ) (k : ℕ) : Bool :=
  (fun as => (fun t => (fun T2 =>
      goR' t (freeOr' T2 t as) (conf' T2 t as) 0 (repl' (Nat.sub (Nat.succ k) (len' l))))
    (tw' (mapPriv' t as) 0 0)) (tw' as 0 0)) (mapW' l)

theorem classR'_eq (l : List ℕ) (k : ℕ) : classR' l k = classR l k := by
  show goR' (tw' (mapW' l) 0 0) (freeOr' (tw' (mapPriv' (tw' (mapW' l) 0 0) (mapW' l)) 0 0)
      (tw' (mapW' l) 0 0) (mapW' l))
    (conf' (tw' (mapPriv' (tw' (mapW' l) 0 0) (mapW' l)) 0 0) (tw' (mapW' l) 0 0) (mapW' l)) 0
    (repl' (Nat.sub (Nat.succ k) (len' l))) =
    goR (tw (l.map rectW) 0 0) (freeOr (tw ((l.map rectW).map (priv (tw (l.map rectW) 0 0))) 0 0)
      (tw (l.map rectW) 0 0) (l.map rectW))
    ((l.map rectW).filter (fun a => !(isFree (tw ((l.map rectW).map (priv (tw (l.map rectW) 0 0))) 0 0)
      (tw (l.map rectW) 0 0) a))) 0
    (List.replicate (Nat.sub (Nat.succ k) l.length) (0, 0))
  rw [goR'_eq, mapW'_eq, tw'_eq, mapPriv'_eq, tw'_eq, freeOr'_eq, conf'_eq, repl'_eq, len'_eq]

theorem classR'_ok (m : Bool) : PruneOK m classR' := by
  intro l k hnd hR
  rw [classR'_eq]
  exact classR_ok m l k hnd hR
