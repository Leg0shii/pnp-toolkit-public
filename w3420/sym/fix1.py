s=open('SymPart.lean').read()
a=s.index('theorem dsw_perm'); b=s.index('theorem BitPerm.and')
new='''/-- the bit permutation of `dsw mk d`. -/
def dpi (mk d i : ℕ) : ℕ :=
  if mk.testBit i = true then i + d else if d ≤ i ∧ mk.testBit (i - d) = true then i - d else i

theorem dpi_a (mk d i : ℕ) (h : mk.testBit i = true) : dpi mk d i = i + d := by
  unfold dpi; rw [if_pos h]

theorem dpi_b (mk d i : ℕ) (h : mk.testBit i = false) (h2 : d ≤ i) (h3 : mk.testBit (i - d) = true) :
    dpi mk d i = i - d := by
  unfold dpi; rw [if_neg (by rw [h]; exact Bool.false_ne_true), if_pos ⟨h2, h3⟩]

theorem dpi_c (mk d i : ℕ) (h : mk.testBit i = false) (h2 : ¬ (d ≤ i ∧ mk.testBit (i - d) = true)) :
    dpi mk d i = i := by
  unfold dpi; rw [if_neg (by rw [h]; exact Bool.false_ne_true), if_neg h2]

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

'''
s=s[:a]+new+s[b:]
s=s.replace("exact ⟨i', by rw [hi', hi]⟩","exact ⟨i', by show q (p i') = j; rw [hi', hi]⟩")
s=s.replace('''  rw [e, Nat.testBit_two_pow_sub_succ h', Nat.testBit_xor, tbOnes]
  cases decide (i < 24) <;> cases d.testBit i <;> rfl''','''  rw [e, Nat.testBit_two_pow_sub_succ h', Nat.testBit_xor, tbOnes]
  by_cases hi : i < 24
  · simp [hi]
  · have h3 : d.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h' (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi)))
    simp [hi, h3]''')
s=s.replace('rw [List.toFinset_eq_of_perm _ _ (sort\'_perm _), List.toFinset_map]','''rw [List.toFinset_eq_of_perm _ _ (sort'_perm _)]
    ext y
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]''')
open('SymPart.lean','w').write(s)
