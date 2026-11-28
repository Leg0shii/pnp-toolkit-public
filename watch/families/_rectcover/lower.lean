import Mathlib
import PEqualNP.Defs

namespace @NS@

-- Lower bound for a rectangle cover by an exhaustive search that the kernel runs.
-- Each rectangle of a supposed cover is tracked by a hull (a set of rows and a set of columns it is
-- known to contain). The entries are visited in a fixed order; an entry not yet inside a hull must lie
-- in one of the rectangles already tracked (whose hull grows, and must stay inside the colour) or in a
-- new rectangle (allowed only while fewer than the stated number are in use). Every branch dies.

def rows : List ℕ := @ROWS@

def E (i j : ℕ) : Bool := @EDEF@

def RC : ℕ := @RC@

def CC : ℕ := @CC@

def rc (i : ℕ) : ℕ := (RC >>> (@M@ * i)) % 2 ^ @M@

def cc (j : ℕ) : ℕ := (CC >>> (@N@ * j)) % 2 ^ @N@

abbrev Hull := ℕ × ℕ

def compat (h : Hull) (i j : ℕ) : Bool := (h.2 &&& rc i == h.2) && (h.1 &&& cc j == h.1)

def covered : List Hull → ℕ → ℕ → Bool
  | [], _, _ => false
  | h :: t, i, j => (h.1.testBit i && h.2.testBit j) || covered t i j

def grow (h : Hull) (i j : ℕ) : Hull := (h.1 ||| 2 ^ i, h.2 ||| 2 ^ j)

def branch (cont : List Hull → Bool) (i j : ℕ) : List Hull → List Hull → Bool
  | _, [] => true
  | pre, h :: post =>
    (!(compat h i j) || cont (pre.reverseAux (grow h i j :: post))) && branch cont i j (h :: pre) post

def search : List (ℕ × ℕ) → List Hull → Bool
  | [], _ => false
  | e :: rest, hs =>
    if covered hs e.1 e.2 then search rest hs
    else branch (search rest) e.1 e.2 [] hs &&
      (Nat.ble @K@ hs.length || search rest ((2 ^ e.1, 2 ^ e.2) :: hs))

def ord : List (ℕ × ℕ) := @ORD@

abbrev Rect := Finset (Fin @N@) × Finset (Fin @M@)

def Sub (h : Hull) (r : Rect) : Prop :=
  (∀ a, h.1.testBit a = true → ∃ ha : a < @N@, (⟨a, ha⟩ : Fin @N@) ∈ r.1) ∧
  (∀ b, h.2.testBit b = true → ∃ hb : b < @M@, (⟨b, hb⟩ : Fin @M@) ∈ r.2)

def Mono (r : Rect) : Prop := ∀ i ∈ r.1, ∀ j ∈ r.2, E i.val j.val = true

theorem link : ∀ i : Fin @N@, ∀ j : Fin @M@,
    (rc i.val).testBit j.val = E i.val j.val ∧ (cc j.val).testBit i.val = E i.val j.val := by
  decide +kernel

theorem ordOK : ord.all (fun e => decide (e.1 < @N@) && decide (e.2 < @M@) && E e.1 e.2) = true := by
  decide +kernel

theorem searchOK : search ord [] = true := by
  decide +kernel

theorem compat_of (h : Hull) (r : Rect) (hs : Sub h r) (hm : Mono r) (i : Fin @N@) (j : Fin @M@)
    (hi : i ∈ r.1) (hj : j ∈ r.2) : compat h i.val j.val = true := by
  unfold compat
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  constructor
  · apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_and]
    cases hb : h.2.testBit b with
    | false => rfl
    | true =>
      obtain ⟨hb', hmem⟩ := hs.2 b hb
      have e := hm i hi ⟨b, hb'⟩ hmem
      have l := (link i ⟨b, hb'⟩).1
      simp only [] at e l
      rw [l, e]
      rfl
  · apply Nat.eq_of_testBit_eq
    intro a
    rw [Nat.testBit_and]
    cases ha : h.1.testBit a with
    | false => rfl
    | true =>
      obtain ⟨ha', hmem⟩ := hs.1 a ha
      have e := hm ⟨a, ha'⟩ hmem j hj
      have l := (link ⟨a, ha'⟩ j).2
      simp only [] at e l
      rw [l, e]
      rfl

theorem grow_sub (h : Hull) (r : Rect) (hs : Sub h r) (i : Fin @N@) (j : Fin @M@)
    (hi : i ∈ r.1) (hj : j ∈ r.2) : Sub (grow h i.val j.val) r := by
  constructor
  · intro a ha
    simp only [grow, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at ha
    rcases ha with ha | ha
    · exact hs.1 a ha
    · subst ha
      exact ⟨i.isLt, hi⟩
  · intro b hb
    simp only [grow, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with hb | hb
    · exact hs.2 b hb
    · subst hb
      exact ⟨j.isLt, hj⟩

theorem new_sub (r : Rect) (i : Fin @N@) (j : Fin @M@) (hi : i ∈ r.1) (hj : j ∈ r.2) :
    Sub ((2 ^ i.val, 2 ^ j.val) : Hull) r := by
  constructor
  · intro a ha
    simp only [Nat.testBit_two_pow, decide_eq_true_eq] at ha
    subst ha
    exact ⟨i.isLt, hi⟩
  · intro b hb
    simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hb
    subst hb
    exact ⟨j.isLt, hj⟩

theorem branch_sound (cont : List Hull → Bool) (i : Fin @N@) (j : Fin @M@) (r : Rect)
    (hm : Mono r) (hi : i ∈ r.1) (hj : j ∈ r.2) :
    ∀ (post pre : List Hull) (rs1 rs2 : List Rect), branch cont i.val j.val pre post = true →
      List.Forall₂ Sub pre.reverse rs1 → List.Forall₂ Sub post rs2 → r ∈ rs2 →
      ∃ hs', cont hs' = true ∧ List.Forall₂ Sub hs' (rs1 ++ rs2) := by
  intro post
  induction post with
  | nil =>
    intro pre rs1 rs2 _ _ h2 hr
    cases h2
    cases hr
  | cons h post ih =>
    intro pre rs1 rs2 hb h1 h2 hr
    cases h2 with
    | cons hh0 hrest =>
      rename_i r0 rs2'
      simp only [branch, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hb
      obtain ⟨hhead, htail⟩ := hb
      by_cases hr0 : r = r0
      · subst hr0
        have hc := compat_of h r hh0 hm i j hi hj
        rcases hhead with hf | hc'
        · rw [hc] at hf
          cases hf
        · refine ⟨_, hc', ?_⟩
          rw [List.reverseAux_eq]
          exact List.rel_append h1 (List.Forall₂.cons (grow_sub h r hh0 i j hi hj) hrest)
      · have hr' : r ∈ rs2' := by
          rcases List.mem_cons.mp hr with e | e
          · exact absurd e hr0
          · exact e
        have h1' : List.Forall₂ Sub (h :: pre).reverse (rs1 ++ [r0]) := by
          rw [List.reverse_cons]
          exact List.rel_append h1 (List.Forall₂.cons hh0 List.Forall₂.nil)
        obtain ⟨hs', hc', hf⟩ := ih (h :: pre) (rs1 ++ [r0]) rs2' htail h1' hrest hr'
        refine ⟨hs', hc', ?_⟩
        simpa [List.append_assoc] using hf

theorem search_sound (L : List Rect) (hlen : L.length ≤ @K@) (hmono : ∀ r ∈ L, Mono r)
    (hcov : ∀ (i : Fin @N@) (j : Fin @M@), E i.val j.val = true → ∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2) :
    ∀ (o : List (ℕ × ℕ)) (hs : List Hull) (rs : List Rect),
      o.all (fun e => decide (e.1 < @N@) && decide (e.2 < @M@) && E e.1 e.2) = true →
      List.Forall₂ Sub hs rs → rs.Subperm L → search o hs = true → False := by
  intro o
  induction o with
  | nil =>
    intro hs rs _ _ _ h
    simp [search] at h
  | cons e rest ih =>
    intro hs rs ho hf hsub h
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ho
    obtain ⟨⟨⟨hi, hj⟩, he⟩, horest⟩ := ho
    unfold search at h
    split at h
    · exact ih hs rs horest hf hsub h
    · rw [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨hbr, hnew⟩ := h
      obtain ⟨r, hrL, hri, hrj⟩ := hcov ⟨e.1, hi⟩ ⟨e.2, hj⟩ he
      by_cases hrs : r ∈ rs
      · obtain ⟨hs', hc', hf'⟩ := branch_sound (search rest) ⟨e.1, hi⟩ ⟨e.2, hj⟩ r (hmono r hrL) hri hrj
          hs [] [] rs hbr List.Forall₂.nil hf hrs
        exact ih hs' rs horest (by simpa using hf') hsub hc'
      · have hsub' : (r :: rs).Subperm L := List.cons_subperm_of_not_mem_of_mem hrs hrL hsub
        have hl := hsub'.length_le
        have hl2 := hf.length_eq
        rcases hnew with hfull | hgo
        · rw [Nat.ble_eq] at hfull
          simp only [List.length_cons] at hl
          omega
        · exact ih _ (r :: rs) horest
            (List.Forall₂.cons (new_sub r ⟨e.1, hi⟩ ⟨e.2, hj⟩ hri hrj) hf) hsub' hgo

end @NS@

theorem @NS@ : @STMT@ := by
  rintro ⟨L, hlen, hz, hc⟩
  refine @NS@.search_sound L hlen ?_ ?_ @NS@.ord [] [] @NS@.ordOK List.Forall₂.nil
    (List.nil_subperm) @NS@.searchOK
  · intro r hr i hi j hj
    have h := hz r hr i hi j hj
    show @NS@.E i.val j.val = true
    unfold @NS@.E @NS@.rows
    rw [h] <;> rfl
  · intro i j he
    apply hc i j
    unfold @NS@.E @NS@.rows at he
    exact @PF2@
