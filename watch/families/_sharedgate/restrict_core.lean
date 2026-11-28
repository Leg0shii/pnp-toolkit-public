import Mathlib
import PEqualNP.Defs

/-!
Two (or more) sums of products sharing their first factors: a lower bound by restriction.

Work with the list of functions computed by the gates. A step that becomes a constant, or equal to
an earlier function, after an input is fixed can be dropped. Fixing one private input at a time
drops two steps, and a potential on the family of restricted outputs drops by at most two.
-/

namespace PEqualNP.Outside.L_meta_15074
open PEqualNP.CircuitLowerBounds

abbrev Fn (N : ℕ) := (Fin N → Bool) → Bool

/-- Constants and input projections. -/
def Base (N : ℕ) : Set (Fn N) :=
  {f | (∃ c : Bool, f = fun _ => c) ∨ ∃ i : Fin N, f = fun x => x i}

def Op {N : ℕ} (S : Set (Fn N)) (f : Fn N) : Prop :=
  ∃ u v, u ∈ S ∧ v ∈ S ∧
    (f = (fun x => u x && v x) ∨ f = (fun x => u x || v x) ∨ f = (fun x => !u x))

/-- Newest step first. -/
def Valid {N : ℕ} : List (Fn N) → Prop
  | [] => True
  | f :: rest => Op (Base N ∪ {g | g ∈ rest}) f ∧ Valid rest

theorem Op.mono {N : ℕ} {S T : Set (Fn N)} (h : S ⊆ T) {f : Fn N} : Op S f → Op T f := by
  rintro ⟨u, v, hu, hv, hf⟩
  exact ⟨u, v, h hu, h hv, hf⟩

def res {N : ℕ} (b : Fin N) (c : Bool) (f : Fn N) : Fn N := fun x => f (Function.update x b c)

theorem res_base {N : ℕ} (b : Fin N) (c : Bool) {f : Fn N} (h : f ∈ Base N) :
    res b c f ∈ Base N := by
  rcases h with ⟨d, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inl ⟨d, rfl⟩
  · by_cases hi : i = b
    · subst hi
      exact Or.inl ⟨c, by funext x; simp [res]⟩
    · exact Or.inr ⟨i, by funext x; simp [res, Function.update_of_ne hi]⟩

theorem res_mem {N : ℕ} (b : Fin N) (c : Bool) {S : List (Fn N)} {f : Fn N}
    (h : f ∈ Base N ∪ {g | g ∈ S}) : res b c f ∈ Base N ∪ {g | g ∈ S.map (res b c)} := by
  rcases h with h | h
  · exact Or.inl (res_base b c h)
  · exact Or.inr (List.mem_map.2 ⟨f, h, rfl⟩)

theorem valid_map {N : ℕ} (b : Fin N) (c : Bool) :
    ∀ {L : List (Fn N)}, Valid L → Valid (L.map (res b c))
  | [], _ => trivial
  | f :: rest, ⟨⟨u, v, hu, hv, hf⟩, hr⟩ => by
    refine ⟨⟨res b c u, res b c v, res_mem b c hu, res_mem b c hv, ?_⟩, valid_map b c hr⟩
    rcases hf with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem mem_remove {N : ℕ} {g : Fn N} (post : List (Fn N)) {pre : List (Fn N)}
    (hg : g ∈ Base N ∪ {h | h ∈ pre}) {w : Fn N}
    (hw : w ∈ Base N ∪ {h | h ∈ post ++ g :: pre}) : w ∈ Base N ∪ {h | h ∈ post ++ pre} := by
  rcases hw with hw | hw
  · exact Or.inl hw
  · rcases List.mem_append.1 hw with h1 | h1
    · exact Or.inr (List.mem_append.2 (Or.inl h1))
    · rcases List.mem_cons.1 h1 with rfl | h2
      · rcases hg with hg | hg
        · exact Or.inl hg
        · exact Or.inr (List.mem_append.2 (Or.inr hg))
      · exact Or.inr (List.mem_append.2 (Or.inr h2))

theorem valid_remove {N : ℕ} {g : Fn N} : ∀ (post : List (Fn N)) {pre : List (Fn N)},
    Valid (post ++ g :: pre) → g ∈ Base N ∪ {h | h ∈ pre} → Valid (post ++ pre)
  | [], _, h, _ => h.2
  | _ :: post, _, ⟨ho, hr⟩, hg =>
    ⟨Op.mono (fun _ hw => mem_remove post hg hw) ho, valid_remove post hr hg⟩

theorem valid_drop {N : ℕ} : ∀ (post : List (Fn N)) {rest : List (Fn N)},
    Valid (post ++ rest) → Valid rest
  | [], _, h => h
  | _ :: post, _, ⟨_, hr⟩ => valid_drop post hr

def Indep {N : ℕ} (b : Fin N) (f : Fn N) : Prop := ∀ x c, f (Function.update x b c) = f x

theorem split_first {N : ℕ} (b : Fin N) : ∀ (L : List (Fn N)), (∃ f ∈ L, ¬ Indep b f) →
    ∃ post g pre, L = post ++ g :: pre ∧ ¬ Indep b g ∧ ∀ f ∈ pre, Indep b f
  | [], h => by
    obtain ⟨f, hf, _⟩ := h
    simp at hf
  | f :: rest, h => by
    by_cases hr : ∃ f' ∈ rest, ¬ Indep b f'
    · obtain ⟨post, g, pre, rfl, hg, hp⟩ := split_first b rest hr
      exact ⟨f :: post, g, pre, rfl, hg, hp⟩
    · push Not at hr
      obtain ⟨f', hf', hn⟩ := h
      rcases List.mem_cons.1 hf' with rfl | h2
      · exact ⟨[], f', rest, rfl, hn, hr⟩
      · exact absurd (hr f' h2) hn

theorem base_cases {N : ℕ} (b : Fin N) {f : Fn N} (h : f ∈ Base N) :
    Indep b f ∨ f = fun x => x b := by
  rcases h with ⟨d, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inl fun _ _ => rfl
  · by_cases hi : i = b
    · subst hi
      exact Or.inr rfl
    · exact Or.inl fun x c => by simp [Function.update_of_ne hi]

/-- The first step that depends on `b` becomes constant for one value of `b`. -/
theorem kill {N : ℕ} (b : Fin N) {S : Set (Fn N)} {g : Fn N} (ho : Op S g)
    (hS : ∀ u ∈ S, Indep b u ∨ u = fun x => x b) (hn : ¬ Indep b g) :
    ∃ c d : Bool, ∀ x : Fin N → Bool, x b = c → g x = d := by
  obtain ⟨u, v, hu, hv, hf⟩ := ho
  rcases hf with rfl | rfl | rfl
  · rcases hS u hu with iu | rfl
    · rcases hS v hv with iv | rfl
      · exact absurd (fun x c => by show (u _ && v _) = _; rw [iu, iv]) hn
      · exact ⟨false, false, fun x hx => by simp [hx]⟩
    · exact ⟨false, false, fun x hx => by simp [hx]⟩
  · rcases hS u hu with iu | rfl
    · rcases hS v hv with iv | rfl
      · exact absurd (fun x c => by show (u _ || v _) = _; rw [iu, iv]) hn
      · exact ⟨true, true, fun x hx => by simp [hx]⟩
    · exact ⟨true, true, fun x hx => by simp [hx]⟩
  · rcases hS u hu with iu | rfl
    · exact absurd (fun x c => by show (!u _) = _; rw [iu]) hn
    · exact ⟨false, true, fun x hx => by simp [hx]⟩

theorem fixed_res {N : ℕ} {b : Fin N} {c d : Bool} {u : Fn N}
    (h : ∀ x : Fin N → Bool, x b = c → u x = d) : res b c u = fun _ => d := by
  funext x
  exact h _ (by simp)

theorem indep_res {N : ℕ} {b : Fin N} {c : Bool} {u : Fn N} (h : Indep b u) : res b c u = u := by
  funext x
  exact h x c

/-- A later step that depends on `b` through operands that are fixed or independent is
redundant after the restriction. -/
theorem redundant {N : ℕ} (b : Fin N) (c : Bool) {T : List (Fn N)} {h : Fn N}
    (ho : Op (Base N ∪ {u | u ∈ T}) h)
    (hT : ∀ u ∈ T, Indep b u ∨ ∃ d : Bool, ∀ x : Fin N → Bool, x b = c → u x = d)
    (hn : ¬ Indep b h) : res b c h ∈ Base N ∪ {u | u ∈ T.map (res b c)} := by
  have key : ∀ u ∈ Base N ∪ {u | u ∈ T},
      Indep b u ∨ ∃ d : Bool, ∀ x : Fin N → Bool, x b = c → u x = d := by
    rintro u (hu | hu)
    · rcases base_cases b hu with h1 | rfl
      · exact Or.inl h1
      · exact Or.inr ⟨c, fun x hx => hx⟩
    · exact hT u hu
  obtain ⟨u, v, hu, hv, hf⟩ := ho
  have mu' := res_mem b c hu
  have mv' := res_mem b c hv
  have cst : ∀ d : Bool, (fun _ => d : Fn N) ∈ Base N ∪ {u | u ∈ T.map (res b c)} :=
    fun d => Or.inl (Or.inl ⟨d, rfl⟩)
  rcases hf with rfl | rfl | rfl
  · have e : res b c (fun x => u x && v x) = fun x => res b c u x && res b c v x := rfl
    rw [e]
    rcases key u hu with iu | ⟨d, hd⟩
    · rcases key v hv with iv | ⟨d, hd⟩
      · exact absurd (fun x c => by show (u _ && v _) = _; rw [iu, iv]) hn
      · rw [fixed_res hd]
        cases d
        · simpa using cst false
        · simpa using mu'
    · rw [fixed_res hd]
      cases d
      · simpa using cst false
      · simpa using mv'
  · have e : res b c (fun x => u x || v x) = fun x => res b c u x || res b c v x := rfl
    rw [e]
    rcases key u hu with iu | ⟨d, hd⟩
    · rcases key v hv with iv | ⟨d, hd⟩
      · exact absurd (fun x c => by show (u _ || v _) = _; rw [iu, iv]) hn
      · rw [fixed_res hd]
        cases d
        · simpa using mu'
        · simpa using cst true
    · rw [fixed_res hd]
      cases d
      · simpa using mv'
      · simpa using cst true
  · have e : res b c (fun x => !u x) = fun x => !res b c u x := rfl
    rw [e]
    rcases key u hu with iu | ⟨d, hd⟩
    · exact absurd (fun x c => by show (!u _) = _; rw [iu]) hn
    · rw [fixed_res hd]
      exact cst (!d)

/-! ### The family -/

inductive St
  | var
  | unit
  | gone
  deriving DecidableEq

def term : St → Bool → Bool → Bool
  | St.var, a, b => a && b
  | St.unit, a, _ => a
  | St.gone, _, _ => false

theorem term_false (s : St) (b : Bool) : term s false b = false := by
  cases s <;> simp [term]

section family
variable {N k t : ℕ} (A : Fin t → Fin N) (Bx : Fin k → Fin t → Fin N)

def F (σ : Fin k → Fin t → St) (i : Fin k) : Fn N :=
  fun x => decide (∃ j, term (σ i j) (x (A j)) (x (Bx i j)) = true)

theorem F_true {σ : Fin k → Fin t → St} {i : Fin k} {x : Fin N → Bool} (j : Fin t)
    (h : term (σ i j) (x (A j)) (x (Bx i j)) = true) : F A Bx σ i x = true :=
  decide_eq_true ⟨j, h⟩

theorem F_false {σ : Fin k → Fin t → St} {i : Fin k} {x : Fin N → Bool}
    (h : ∀ j, term (σ i j) (x (A j)) (x (Bx i j)) = false) : F A Bx σ i x = false :=
  decide_eq_false (by rintro ⟨j, hj⟩; rw [h j] at hj; cases hj)

def m (r : Fin t → St) : ℕ :=
  if (Finset.univ.filter fun j => r j = St.var).card = 0 then 0
  else 2 * (Finset.univ.filter fun j => r j = St.var).card - 1 +
    (if ∃ j, r j = St.unit then 1 else 0)

def mu (σ : Fin k → Fin t → St) : ℕ := ∑ i, m (σ i)

theorem m_step (r : Fin t → St) (j : Fin t) (hv : r j = St.var) (s : St) (hs : s ≠ St.var) :
    m r ≤ m (Function.update r j s) + 2 := by
  have hf : (Finset.univ.filter fun j' => Function.update r j s j' = St.var)
      = (Finset.univ.filter fun j' => r j' = St.var).erase j := by
    ext j'
    by_cases h : j' = j
    · subst h
      simp [hs]
    · simp [h]
  have hc : (Finset.univ.filter fun j' => Function.update r j s j' = St.var).card + 1
      = (Finset.univ.filter fun j' => r j' = St.var).card := by
    rw [hf]
    exact Finset.card_erase_add_one (by simp [hv])
  by_cases hu : ∃ j', r j' = St.unit
  · have hu' : ∃ j', Function.update r j s j' = St.unit := by
      obtain ⟨j', h⟩ := hu
      have hne : j' ≠ j := by
        rintro rfl
        rw [hv] at h
        cases h
      exact ⟨j', by rw [Function.update_of_ne hne]; exact h⟩
    unfold m
    rw [ite_eq_left hu, ite_eq_left hu']
    split_ifs <;> omega
  · unfold m
    rw [ite_eq_right hu]
    split_ifs <;> omega

theorem m_single (r : Fin t → St) (j : Fin t) (hv : r j = St.var)
    (hall : ∀ j', j' ≠ j → r j' = St.gone) : m r = 1 := by
  have hf : (Finset.univ.filter fun j' => r j' = St.var) = {j} := by
    ext j'
    by_cases h : j' = j
    · subst h
      simp [hv]
    · simp [hall j' h, h]
  have hu : ¬ ∃ j', r j' = St.unit := by
    rintro ⟨j', h⟩
    by_cases h' : j' = j
    · subst h'
      rw [hv] at h
      cases h
    · rw [hall j' h'] at h
      cases h
  unfold m
  rw [hf, ite_eq_right hu]
  simp

theorem mu_le (σ : Fin k → Fin t → St) (i : Fin k) (r' : Fin t → St) (c : ℕ)
    (h : m (σ i) ≤ m r' + c) : mu σ ≤ mu (Function.update σ i r') + c := by
  unfold mu
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun i' => m (Function.update σ i r' i')) (Finset.mem_univ i)]
  have h1 : ∑ x ∈ Finset.univ.erase i, m (Function.update σ i r' x)
      = ∑ x ∈ Finset.univ.erase i, m (σ x) :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [h1, Function.update_self]
  omega

variable (hAA : Function.Injective A) (hAB : ∀ j i' j', A j ≠ Bx i' j')
  (hBB : ∀ i j i' j', Bx i j = Bx i' j' → i = i' ∧ j = j')

include hAB hBB in
theorem res_F (σ : Fin k → Fin t → St) (i : Fin k) (j : Fin t) (hv : σ i j = St.var) (c : Bool)
    (i' : Fin k) :
    res (Bx i j) c (F A Bx σ i') = F A Bx (Function.update σ i
      (Function.update (σ i) j (if c then St.unit else St.gone))) i' := by
  funext x
  simp only [res, F]
  congr 1
  apply propext
  apply exists_congr
  intro j'
  rw [Function.update_of_ne (hAB j' i j)]
  by_cases hi : i' = i
  · subst hi
    by_cases hj : j' = j
    · subst hj
      simp only [Function.update_self, hv]
      cases c <;> simp [term]
    · have hne : Bx i' j' ≠ Bx i' j := fun h => hj (hBB _ _ _ _ h).2
      rw [Function.update_of_ne hne, Function.update_self, Function.update_of_ne hj]
  · have hne : Bx i' j' ≠ Bx i j := fun h => hi (hBB _ _ _ _ h).1
    rw [Function.update_of_ne hne, Function.update_of_ne hi]

include hAA hAB hBB in
theorem main : ∀ (n : ℕ) (L : List (Fn N)) (σ : Fin k → Fin t → St), Valid L → L.length = n →
    (∀ i, F A Bx σ i ∈ Base N ∪ {g | g ∈ L}) → mu σ ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L σ hL hlen hF
  by_cases hvar : ∃ i j, σ i j = St.var
  swap
  · have h0 : ∀ i, m (σ i) = 0 := fun i => by
      have : (Finset.univ.filter fun j => σ i j = St.var) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun j _ h => hvar ⟨i, j, h⟩
      simp [m, this]
    simp [mu, h0]
  obtain ⟨i, j, hv⟩ := hvar
  -- evaluation points
  have hbA : ∀ j', Bx i j ≠ A j' := fun j' h => hAB j' i j h.symm
  -- the output depends on b
  have hdep : ¬ Indep (Bx i j) (F A Bx σ i) := by
    intro h
    have h1 := h (fun q => decide (q = A j)) true
    have h2 : F A Bx σ i (Function.update (fun q => decide (q = A j)) (Bx i j) true) = true :=
      F_true A Bx j (by rw [hv, Function.update_of_ne (hAB j i j), Function.update_self]; simp [term])
    have h3 : F A Bx σ i (fun q => decide (q = A j)) = false :=
      F_false A Bx fun j' => by
        by_cases hj : j' = j
        · subst hj
          rw [hv]
          simp [term, (hAB j' i j').symm]
        · have : decide (A j' = A j) = false := decide_eq_false fun h => hj (hAA h)
          simp only [this]
          exact term_false _ _
    rw [h2, h3] at h1
    cases h1
  have hFL : F A Bx σ i ∈ L := by
    rcases hF i with hb | hl
    · rcases base_cases (Bx i j) hb with h1 | h1
      · exact absurd h1 hdep
      · exfalso
        have h2 := congrFun h1 (fun q => decide (q = Bx i j))
        have h3 : F A Bx σ i (fun q => decide (q = Bx i j)) = false :=
          F_false A Bx fun j' => by
            have : decide (A j' = Bx i j) = false := decide_eq_false (hAB j' i j)
            simp only [this]
            exact term_false _ _
        rw [h3] at h2
        simp at h2
    · exact hl
  obtain ⟨post, g, pre, rfl, hg, hpre⟩ := split_first (Bx i j) L ⟨_, hFL, hdep⟩
  have hop : Op (Base N ∪ {u | u ∈ pre}) g := (valid_drop post hL).1
  obtain ⟨c, d, hcd⟩ := kill (Bx i j) hop (fun u hu => by
    rcases hu with hu | hu
    · exact base_cases (Bx i j) hu
    · exact Or.inl (hpre u hu)) hg
  have hgres : res (Bx i j) c g ∈ Base N := Or.inl ⟨d, fixed_res hcd⟩
  have hσ' := res_F A Bx hAB hBB σ i j hv c
  have hM := valid_map (Bx i j) c hL
  by_cases hpost : ∃ f ∈ post, ¬ Indep (Bx i j) f
  · obtain ⟨post2, h, post1, rfl, hh, hp1⟩ := split_first (Bx i j) post hpost
    have hL' : Valid (post2 ++ h :: (post1 ++ g :: pre)) := by
      simpa [List.append_assoc] using hL
    have hoh : Op (Base N ∪ {u | u ∈ post1 ++ g :: pre}) h := (valid_drop post2 hL').1
    have hred := redundant (Bx i j) c hoh (fun u hu => by
      rcases List.mem_append.1 hu with h1 | h1
      · exact Or.inl (hp1 u h1)
      · rcases List.mem_cons.1 h1 with rfl | h2
        · exact Or.inr ⟨d, hcd⟩
        · exact Or.inl (hpre u h2)) hh
    have hM' := valid_map (Bx i j) c hL'
    simp only [List.map_append, List.map_cons] at hM' hred
    have V1 := valid_remove _ hM' hred
    rw [← List.append_assoc] at V1
    have V2 := valid_remove _ V1 (Or.inl hgres)
    have hn2 : 2 ≤ n := by
      simp only [List.length_append, List.length_cons] at hlen
      omega
    have hl2 : (post2.map (res (Bx i j) c) ++ post1.map (res (Bx i j) c)
        ++ pre.map (res (Bx i j) c)).length = n - 2 := by
      simp only [List.length_append, List.length_cons, List.length_map] at hlen ⊢
      omega
    have hrec := ih (n - 2) (by omega) _ _ V2 hl2 (fun i' => by
      rw [← hσ' i']
      have h1 := res_mem (Bx i j) c (hF i')
      have h1' : res (Bx i j) c (F A Bx σ i') ∈ Base N ∪ {u | u ∈ post2.map (res (Bx i j) c)
          ++ res (Bx i j) c h :: (post1.map (res (Bx i j) c) ++ res (Bx i j) c g
            :: pre.map (res (Bx i j) c))} := by
        simpa [List.map_append, List.map_cons, List.append_assoc] using h1
      have h2 := mem_remove _ hred h1'
      rw [← List.append_assoc] at h2
      exact mem_remove _ (Or.inl hgres) h2)
    have hstep := mu_le σ i (Function.update (σ i) j (if c then St.unit else St.gone)) 2
      (m_step (σ i) j hv _ (by cases c <;> simp))
    omega
  · push Not at hpost
    have hFg : F A Bx σ i = g := by
      rcases List.mem_append.1 hFL with h1 | h1
      · exact absurd (hpost _ h1) hdep
      · rcases List.mem_cons.1 h1 with h2 | h2
        · exact h2
        · exact absurd (hpre _ h2) hdep
    rw [← hFg] at hcd
    -- the four possible shapes
    have hz : F A Bx σ i (fun _ => false) = false :=
      F_false A Bx fun j' => term_false _ _
    have hb1 : F A Bx σ i (fun q => decide (q = Bx i j)) = false :=
      F_false A Bx fun j' => by
        have : decide (A j' = Bx i j) = false := decide_eq_false (hAB j' i j)
        simp only [this]
        exact term_false _ _
    have hab : F A Bx σ i (fun q => decide (q = A j) || decide (q = Bx i j)) = true :=
      F_true A Bx j (by rw [hv]; simp [term])
    cases c
    · cases d
      · -- an AND with b on top: the output is the single term
        have hsing : ∀ j', j' ≠ j → σ i j' = St.gone := by
          intro j' hne
          have hbne : Bx i j ≠ Bx i j' := fun h => hne (hBB _ _ _ _ h).2.symm
          cases hs : σ i j' with
          | gone => rfl
          | var =>
            exfalso
            have h1 := hcd (fun q => decide (q = A j') || decide (q = Bx i j'))
              (by simp [hbA j', hbne])
            have h2 : F A Bx σ i (fun q => decide (q = A j') || decide (q = Bx i j')) = true :=
              F_true A Bx j' (by rw [hs]; simp [term])
            rw [h2] at h1
            cases h1
          | unit =>
            exfalso
            have h1 := hcd (fun q => decide (q = A j')) (by simp [hbA j'])
            have h2 : F A Bx σ i (fun q => decide (q = A j')) = true :=
              F_true A Bx j' (by rw [hs]; simp [term])
            rw [h2] at h1
            cases h1
        simp only [List.map_append, List.map_cons] at hM
        have V1 := valid_remove _ hM (Or.inl hgres)
        have hn1 : 1 ≤ n := by
          simp only [List.length_append, List.length_cons] at hlen
          omega
        have hl1 : (post.map (res (Bx i j) false) ++ pre.map (res (Bx i j) false)).length
            = n - 1 := by
          simp only [List.length_append, List.length_cons, List.length_map] at hlen ⊢
          omega
        have hrec := ih (n - 1) (by omega) _ _ V1 hl1 (fun i' => by
          rw [← hσ' i']
          have h1 := res_mem (Bx i j) false (hF i')
          simp only [List.map_append, List.map_cons] at h1
          exact mem_remove _ (Or.inl hgres) h1)
        have hstep := mu_le σ i (Function.update (σ i) j
          (if false then St.unit else St.gone)) 1
          (by rw [m_single (σ i) j hv hsing]; omega)
        omega
      · have h1 := hcd (fun _ => false) rfl
        rw [hz] at h1
        cases h1
    · cases d
      · have h1 := hcd (fun q => decide (q = A j) || decide (q = Bx i j)) (by simp)
        rw [hab] at h1
        cases h1
      · have h1 := hcd (fun q => decide (q = Bx i j)) (by simp)
        rw [hb1] at h1
        cases h1

end family

/-! ### Circuits -/

def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem wires_valid (N : ℕ) : ∀ (gs : List Gate),
    (∀ g ∈ gs, (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2) →
    ∃ L : List (Fn N), Valid L ∧ L.length = gs.length ∧
      (∀ x : Fin N → Bool, (gs.foldl stepW (List.ofFn x)).length = N + gs.length) ∧
      ∀ i, (fun x : Fin N → Bool => (gs.foldl stepW (List.ofFn x)).getD i false)
        ∈ Base N ∪ {h | h ∈ L} := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨[], trivial, rfl, fun x => by simp, fun i => ?_⟩
    by_cases hi : i < N
    · exact Or.inl (Or.inr ⟨⟨i, hi⟩, by funext x; simp [List.getD, hi]⟩)
    · exact Or.inl (Or.inl ⟨false, by funext x; simp [List.getD, hi]⟩)
  | append_singleton gs g ih =>
    intro hfi
    obtain ⟨L, hV, hlen, hwl, hmem⟩ := ih fun g' hg' => hfi g' (List.mem_append.2 (Or.inl hg'))
    obtain ⟨hop, hin⟩ := hfi g (List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl)))
    have hmem' : ∀ i, (fun x : Fin N → Bool => (gs.foldl stepW (List.ofFn x)).getD i false)
        ∈ Base N ∪ {h | h ∈ L} := hmem
    let fg : Fn N := fun x => g.op.eval (g.inputs.map fun i => (gs.foldl stepW (List.ofFn x)).getD i false)
    have ctrue : (fun _ => true : Fn N) ∈ Base N ∪ {h | h ∈ L} := Or.inl (Or.inl ⟨true, rfl⟩)
    have cfalse : (fun _ => false : Fn N) ∈ Base N ∪ {h | h ∈ L} := Or.inl (Or.inl ⟨false, rfl⟩)
    have hfg : Op (Base N ∪ {h | h ∈ L}) fg := by
      rcases hgi : g.inputs with _ | ⟨a, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩
      · rcases hop with h | h | h
        · exact ⟨_, _, ctrue, ctrue, Or.inl (by funext x; simp [fg, hgi, h, GateOp.eval])⟩
        · exact ⟨_, _, cfalse, cfalse, Or.inl (by funext x; simp [fg, hgi, h, GateOp.eval])⟩
        · exact ⟨_, _, ctrue, ctrue, Or.inl (by funext x; simp [fg, hgi, h, GateOp.eval])⟩
      · rcases hop with h | h | h
        · exact ⟨_, _, hmem' a, hmem' a, Or.inl (by funext x; simp [fg, hgi, h, GateOp.eval])⟩
        · exact ⟨_, _, hmem' a, hmem' a, Or.inr (Or.inl (by funext x; simp [fg, hgi, h, GateOp.eval]))⟩
        · exact ⟨_, _, hmem' a, hmem' a, Or.inr (Or.inr (by funext x; simp [fg, hgi, h, GateOp.eval]))⟩
      · rcases hop with h | h | h
        · exact ⟨_, _, hmem' a, hmem' a2, Or.inl (by funext x; simp [fg, hgi, h, GateOp.eval])⟩
        · exact ⟨_, _, hmem' a, hmem' a2, Or.inr (Or.inl (by funext x; simp [fg, hgi, h, GateOp.eval]))⟩
        · exact ⟨_, _, hmem' a, hmem' a2, Or.inr (Or.inr (by funext x; simp [fg, hgi, h, GateOp.eval]))⟩
      · rw [hgi] at hin
        simp at hin
    refine ⟨fg :: L, ⟨hfg, hV⟩, by simp [hlen], fun x => ?_, fun i => ?_⟩
    · rw [List.foldl_append]
      simp [stepW, hwl x]
      omega
    · have hstep : ∀ x : Fin N → Bool, (gs ++ [g]).foldl stepW (List.ofFn x)
          = gs.foldl stepW (List.ofFn x) ++ [fg x] := fun x => by
        rw [List.foldl_append]
        rfl
      simp only [hstep]
      by_cases h1 : i < N + gs.length
      · have : (fun x : Fin N → Bool => (gs.foldl stepW (List.ofFn x) ++ [fg x]).getD i false)
            = fun x : Fin N → Bool => (gs.foldl stepW (List.ofFn x)).getD i false := by
          funext x
          rw [List.getD_append _ _ _ _ (by rw [hwl x]; exact h1)]
        rw [this]
        rcases hmem' i with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · by_cases h2 : i = N + gs.length
        · have : (fun x : Fin N → Bool => (gs.foldl stepW (List.ofFn x) ++ [fg x]).getD i false)
              = fg := by
            funext x
            rw [List.getD_append_right _ _ _ _ (by rw [hwl x]; omega), hwl x, h2]
            simp
          rw [this]
          exact Or.inr (List.mem_cons_self ..)
        · have : (fun x : Fin N → Bool => (gs.foldl stepW (List.ofFn x) ++ [fg x]).getD i false)
              = fun _ => false := by
            funext x
            rw [List.getD_append_right _ _ _ _ (by rw [hwl x]; omega), hwl x]
            have : 1 ≤ i - (N + gs.length) := by omega
            rw [List.getD_eq_default _ _ (by simpa using this)]
          rw [this]
          exact Or.inl (Or.inl ⟨false, rfl⟩)

/-- Any fan-in two AND/OR/NOT circuit computing all `k` outputs has at least `k (2t - 1)` gates. -/
theorem lower {N k t : ℕ} (A : Fin t → Fin N) (Bx : Fin k → Fin t → Fin N)
    (hAA : Function.Injective A) (hAB : ∀ j i' j', A j ≠ Bx i' j')
    (hBB : ∀ i j i' j', Bx i j = Bx i' j' → i = i' ∧ j = j') (ht : 0 < t)
    (C : Circuit) (o : Fin k → ℕ) (hC : PEqualNP.MetaComplexity.FanInTwo C)
    (hout : ∀ (x : Fin N → Bool) (i : Fin k),
      (C.wires (List.ofFn x)).getD (o i) false = F A Bx (fun _ _ => St.var) i x) :
    k * (2 * t - 1) ≤ C.size := by
  obtain ⟨L, hV, hlen, -, hmem⟩ := wires_valid N C.gates (fun g hg => by
    have := hC g hg
    simpa using this)
  have hmain := main A Bx hAA hAB hBB C.gates.length L (fun _ _ => St.var) hV hlen (fun i => by
    have : F A Bx (fun _ _ => St.var) i
        = fun x : Fin N → Bool => (C.gates.foldl stepW (List.ofFn x)).getD (o i) false := by
      funext x
      exact (hout x i).symm
    rw [this]
    exact hmem (o i))
  have hmu : mu (fun (_ : Fin k) (_ : Fin t) => St.var) = k * (2 * t - 1) := by
    have : m (fun (_ : Fin t) => St.var) = 2 * t - 1 := by
      have hne : ¬ t = 0 := by omega
      simp [m, hne]
    simp [mu, this]
  rw [hmu] at hmain
  exact hmain

end PEqualNP.Outside.L_meta_15074

