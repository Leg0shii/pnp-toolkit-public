
-- CANONICAL LOOKUP AND REFUTED STATES: a child with K = k + 1 - |l| at least 2 is replaced by
-- the smallest of its 4 images (all images can reach the target together or not at all).  It
-- is closed when that image is in the table of the next level, or in a list `R` of images
-- refuted once by the rule (checked by its own theorems), else the rule must refute it.

/-- the smaller of two sorted lists (lexicographic). -/
noncomputable def minL (a b : List ℕ) : List ℕ := @Ordering.rec (fun _ => List ℕ) a a b (lcmp' a b)

theorem minL_cases (a b : List ℕ) : minL a b = a ∨ minL a b = b := by
  unfold minL
  cases lcmp' a b
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- sorted image of a list. -/
noncomputable def img (f : ℕ → ℕ) (l : List ℕ) : List ℕ := sort' (map' f l)

/-- the smallest of the 4 images. -/
noncomputable def canon (l : List ℕ) : List ℕ := minL (minL (minL l (img sig1 l)) (img sig2 l)) (img sig3 l)

theorem img_reach {m : Bool} {f : ℕ → ℕ} (hf : BitPerm f) (hb : BaseOK f) {l : List ℕ} {k : ℕ}
    (hnd : l.Nodup) (hR : Reach m l.toFinset k) :
    (img f l).Nodup ∧ Reach m (img f l).toFinset k := by
  unfold img
  rw [map'_eq]
  have hp := sort'_perm (l.map f)
  refine ⟨hp.nodup_iff.mpr (List.Nodup.map (fun a b h => hf.inj h) hnd), ?_⟩
  have e : (sort' (l.map f)).toFinset = l.toFinset.image f := by
    rw [List.toFinset_eq_of_perm _ _ hp]
    ext y
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
  rw [e]
  exact hR.image hf hb

theorem canon_reach {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hR : Reach m l.toFinset k) :
    (canon l).Nodup ∧ Reach m (canon l).toFinset k := by
  have h1 := img_reach sig1_perm sig1_base hnd hR
  have h2 := img_reach sig2_perm sig2_base hnd hR
  have h3 := img_reach sig3_perm sig3_base hnd hR
  unfold canon
  rcases minL_cases (minL (minL l (img sig1 l)) (img sig2 l)) (img sig3 l) with e | e <;> rw [e]
  · rcases minL_cases (minL l (img sig1 l)) (img sig2 l) with e | e <;> rw [e]
    · rcases minL_cases l (img sig1 l) with e | e <;> rw [e]
      · exact ⟨hnd, hR⟩
      · exact h1
    · exact h2
  · exact h3

/-- the rule with canonical lookup in `T` and `R` for `K ≥ 2` at level `k0`, else `symP`. -/
noncomputable def RP (P : List ℕ → ℕ → Bool) (T R : Tree) (k0 : ℕ) (l : List ℕ) (k : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) (symP P T k0 l k)
    (forceL (canon l) (fun c => band (bnot (bor (has' T c) (has' R c))) (P c k)))
    (band (Nat.beq k k0) (Nat.ble 2 (Nat.sub (Nat.succ k) (len' l))))

theorem RP_ok {m : Bool} {P : List ℕ → ℕ → Bool} {T R : Tree} {k0 : ℕ}
    (hP : PruneOK m P) (hT : Inv m T k0) (hRi : Inv m R k0) : PruneOK m (RP P T R k0) := by
  intro l k hnd hR
  unfold RP
  cases hb : band (Nat.beq k k0) (Nat.ble 2 (Nat.sub (Nat.succ k) (len' l)))
  · exact symP_ok hP hT l k hnd hR
  · show forceL (canon l) (fun c => band (bnot (bor (has' T c) (has' R c))) (P c k)) = true
    rw [forceL_eq]
    rw [band_eq, Bool.and_eq_true] at hb
    have e : k = k0 := Nat.eq_of_beq_eq_true hb.1
    subst e
    obtain ⟨hnd', hR'⟩ := canon_reach hnd hR
    have hTf : has' T (canon l) = false := by
      cases h : has' T (canon l)
      · rfl
      · rw [has'_eq] at h; exact absurd hR' (hT _ h)
    have hRf : has' R (canon l) = false := by
      cases h : has' R (canon l)
      · rfl
      · rw [has'_eq] at h; exact absurd hR' (hRi _ h)
    rw [hTf, hRf, hP _ k hnd' hR']
    rfl

/-- one level with the canonical lookup. -/
theorem level_R {m : Bool} {P : List ℕ → ℕ → Bool} {prev R T : Tree} {k : ℕ}
    (hP : PruneOK m P) (hinv : Inv m prev k) (hRi : Inv m R k)
    (h : tall (expFast m (RP P prev R k) prev k) T = true) : Inv m T (k + 1) :=
  level_fast (RP_ok hP hinv hRi) hinv h

/-- a list of refuted states: every entry is sorted and refuted by the rule. -/
def refOK (P : List ℕ → ℕ → Bool) (k : ℕ) (x : List ℕ) : Bool := band (sortedB x) (bnot (P x k))

theorem refuted {m : Bool} {P : List ℕ → ℕ → Bool} {R : Tree} {k : ℕ} (hP : PruneOK m P)
    (h : tall (refOK P k) R = true) : Inv m R k := by
  intro x hx hR
  have h1 := thas_all _ R x h hx
  unfold refOK at h1
  rw [band_eq, bnot_eq, Bool.and_eq_true] at h1
  have h2 := hP x k (sortedB_nodup h1.1) hR
  rw [h2] at h1
  exact Bool.noConfusion h1.2

theorem inv_nil (m : Bool) (k : ℕ) : Inv m BinaryTree.nil k := by
  intro x hx
  simp [thas] at hx

/-- the class rule with all its auxiliary definitions unfolded (one closed term for the kernel). -/
noncomputable def cpSub : {f : List ℕ → ℕ → Bool // f = classPS} := by
  refine ⟨?f, ?h⟩
  case h =>
    delta classPS classQS goS tryS chkS chkA' spr repF fld put subM hull hullC rowsOf colsOf orS
      orSL rowM full band bor bnot vs' fcov' priv tw' mapP' mapW' rectW' rect' tb' len' orA' sortD'
      insD' degI'
    beta_reduce
    exact rfl

noncomputable def cpF : List ℕ → ℕ → Bool := cpSub.1

theorem cpF_sound (m : Bool) : PruneOK m cpF := by
  have e : cpF = classP' := cpSub.2.trans classPS_eq
  rw [e]
  exact classP'_sound m

/-- the pruning rule of the table: one-round rectangle test, then the class rule. -/
noncomputable def PR (l : List ℕ) (k : ℕ) : Bool := rectP1' l k && cpF l k

theorem PR_sound : PruneOK false PR := PruneOK.and (rectP1'_ok false) (cpF_sound false)

