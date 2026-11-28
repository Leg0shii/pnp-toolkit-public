import Mathlib
import PEqualNP.Defs

namespace @NS@

-- Lower bound for a rectangle cover by LP duality with integer weights: every entry of the colour gets
-- a weight, every rectangle of the colour carries total weight at most D (an exhaustive row-subset
-- search the kernel runs, pruned by a monotone bound), and the total weight exceeds the stated count
-- times D. A cover by that many rectangles would carry the total weight, which is too much.

def rows : List ℕ := @ROWS@

def col (i : Fin @N@) (j : Fin @M@) : Prop := (rows.getD i.val 0).testBit j.val = @COL@

instance (i : Fin @N@) (j : Fin @M@) : Decidable (col i j) := by unfold col; infer_instance

def wt : List (List ℕ) := @WT@

def W (i : Fin @N@) (j : Fin @M@) : ℕ := (wt.getD i.val []).getD j.val 0

def D : ℕ := @D@

def wCheck : List (Fin @N@) → Finset (Fin @N@) → Finset (Fin @M@) → Bool
  | [], sel, c => decide (∑ j ∈ c, ∑ i ∈ sel, W i j ≤ D)
  | i :: rs, sel, c => decide (∑ j ∈ c, ∑ i' ∈ sel ∪ (i :: rs).toFinset, W i' j ≤ D) ||
      (wCheck rs sel c && wCheck rs (insert i sel) (c.filter fun j => col i j))

theorem wCheck_split (i : Fin @N@) (rs : List (Fin @N@)) (sel : Finset (Fin @N@)) (c : Finset (Fin @M@))
    (a : wCheck rs sel c = true) (b : wCheck rs (insert i sel) (c.filter fun j => col i j) = true) :
    wCheck (i :: rs) sel c = true := by
  simp [wCheck, a, b]

theorem allRows : (@ALL@ : List (Fin @N@)).toFinset = Finset.univ := by decide

theorem mono (sel s A : Finset (Fin @N@)) (c q : Finset (Fin @M@)) (hA : sel ∪ s ⊆ A) (hq : q ⊆ c) :
    ∑ j ∈ q, ∑ i ∈ sel ∪ s, W i j ≤ ∑ j ∈ c, ∑ i ∈ A, W i j :=
  calc ∑ j ∈ q, ∑ i ∈ sel ∪ s, W i j ≤ ∑ j ∈ q, ∑ i ∈ A, W i j :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset hA
    _ ≤ ∑ j ∈ c, ∑ i ∈ A, W i j := Finset.sum_le_sum_of_subset hq

theorem wCheck_sound (todo : List (Fin @N@)) (sel s : Finset (Fin @N@)) (c q : Finset (Fin @M@))
    (pass : wCheck todo sel c = true) (hs : s ⊆ todo.toFinset) (hq : q ⊆ c)
    (clean : ∀ i ∈ s, ∀ j ∈ q, col i j) : ∑ j ∈ q, ∑ i ∈ sel ∪ s, W i j ≤ D := by
  induction todo generalizing sel s c q with
  | nil =>
    have hs0 : s = ∅ := by simpa using hs
    subst hs0
    have lim : ∑ j ∈ c, ∑ i ∈ sel, W i j ≤ D := of_decide_eq_true pass
    exact (mono sel ∅ sel c q (by simp) hq).trans lim
  | cons i rs ih =>
    simp only [wCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at pass
    rcases pass with lim | ⟨skip, take⟩
    · exact (mono sel s _ c q (Finset.union_subset_union (le_refl _) hs) hq).trans lim
    · by_cases his : i ∈ s
      · have hs' : s.erase i ⊆ rs.toFinset := by
          intro a ha
          obtain ⟨hne, has⟩ := Finset.mem_erase.mp ha
          simpa [hne] using hs has
        have hq' : q ⊆ c.filter fun j => col i j := by
          intro j hj
          exact Finset.mem_filter.mpr ⟨hq hj, clean i his j hj⟩
        have done := ih (insert i sel) (s.erase i) (c.filter fun j => col i j) q take hs' hq'
          fun a ha => clean a (Finset.mem_of_mem_erase ha)
        have e : insert i sel ∪ s.erase i = sel ∪ s := by
          ext a
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          by_cases h : a = i
          · subst h; simp [his]
          · simp [h]
        rwa [e] at done
      · have hs' : s ⊆ rs.toFinset := by
          intro a ha
          have hne : a ≠ i := fun h => his (h ▸ ha)
          simpa [hne] using hs ha
        exact ih sel s c q skip hs' hq clean

@TOP@

theorem zeroOff : ∀ i j, ¬ col i j → W i j = 0 := by decide +kernel

set_option maxRecDepth 100000 in
theorem total : @K@ * D < ∑ i, ∑ j, W i j := by decide +kernel

theorem swap (L : List (Finset (Fin @N@) × Finset (Fin @M@)))
    (F : Finset (Fin @N@) × Finset (Fin @M@) → Fin @N@ → Fin @M@ → ℕ) :
    ∑ i, ∑ j, (L.map fun r => F r i j).sum = (L.map fun r => ∑ i, ∑ j, F r i j).sum := by
  induction L with
  | nil => simp
  | cons a t ih => simp [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

theorem rectSum (r : Finset (Fin @N@) × Finset (Fin @M@)) :
    ∑ i, ∑ j, (if i ∈ r.1 ∧ j ∈ r.2 then W i j else 0) = ∑ j ∈ r.2, ∑ i ∈ r.1, W i j := by
  rw [Finset.sum_comm]
  have h : ∀ j, ∑ i, (if i ∈ r.1 ∧ j ∈ r.2 then W i j else 0) =
      if j ∈ r.2 then ∑ i ∈ r.1, W i j else 0 := by
    intro j
    by_cases b : j ∈ r.2
    · simp [b, Finset.sum_ite_mem]
    · simp [b]
  simp only [h]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem impossible (L : List (Finset (Fin @N@) × Finset (Fin @M@))) (hk : L.length ≤ @K@)
    (clean : ∀ r ∈ L, ∀ i ∈ r.1, ∀ j ∈ r.2, col i j)
    (cover : ∀ i j, col i j → ∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2) : False := by
  have rect : ∀ r ∈ L, ∑ j ∈ r.2, ∑ i ∈ r.1, W i j ≤ D := by
    intro r hr
    have h := wCheck_sound @ALL@ ∅ r.1 Finset.univ r.2 top
      (by rw [allRows]; exact Finset.subset_univ _) (Finset.subset_univ _) (clean r hr)
    simpa using h
  have point : ∀ i j, W i j ≤ (L.map fun r => if i ∈ r.1 ∧ j ∈ r.2 then W i j else 0).sum := by
    intro i j
    by_cases h : col i j
    · obtain ⟨r, hr, hi, hj⟩ := cover i j h
      have := List.le_sum_of_mem (List.mem_map_of_mem
        (f := fun r : Finset (Fin @N@) × Finset (Fin @M@) => if i ∈ r.1 ∧ j ∈ r.2 then W i j else 0) hr)
      simpa [hi, hj] using this
    · simp [zeroOff i j h]
  have big : ∑ i, ∑ j, W i j ≤ L.length * D := calc
    ∑ i, ∑ j, W i j ≤ ∑ i, ∑ j, (L.map fun r => if i ∈ r.1 ∧ j ∈ r.2 then W i j else 0).sum :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => point i j
    _ = (L.map fun r => ∑ i, ∑ j, if i ∈ r.1 ∧ j ∈ r.2 then W i j else 0).sum :=
        swap L fun r i j => if i ∈ r.1 ∧ j ∈ r.2 then W i j else 0
    _ = (L.map fun r => ∑ j ∈ r.2, ∑ i ∈ r.1, W i j).sum := by simp only [rectSum]
    _ ≤ (L.map fun _ => D).sum := List.sum_le_sum fun r hr => rect r hr
    _ = L.length * D := by simp
  have := total
  have : L.length * D ≤ @K@ * D := Nat.mul_le_mul_right _ hk
  omega

end @NS@

theorem @NS@ :
  @STMT@ := by
  rintro ⟨L, hk, clean, cover⟩
  exact @NS@.impossible L hk clean cover
