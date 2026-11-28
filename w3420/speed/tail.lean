theorem take10_mem {x : BitVec 24}
    (h : x ∈ ([5521457, 8532035, 3227782, 430348, 11083800, 113184, 902208, 13501056, 15731968,
      5689661] : List (BitVec 24))) : x.toNat ∈ base10 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem base10_mem {y : ℕ} (h : y ∈ base10) :
    BitVec.ofNat 24 y ∈ ([5521457, 8532035, 3227782, 430348, 11083800, 113184, 902208, 13501056,
      15731968, 5689661] : List (BitVec 24)) ∧ (BitVec.ofNat 24 y).toNat = y := by
  simp only [base10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, rfl⟩

theorem orig_sound (hc : NoStartH false 14) :
    ¬∃ (x1 : List (BitVec (24 : ℕ))),     x1.length = (24 : ℕ) ∧       List.take (10 : ℕ) x1 = [(5521457 : BitVec (24 : ℕ)), (8532035 : BitVec (24 : ℕ)), (3227782 : BitVec (24 : ℕ)), (430348 : BitVec (24 : ℕ)), (11083800 : BitVec (24 : ℕ)), (113184 : BitVec (24 : ℕ)), (902208 : BitVec (24 : ℕ)), (13501056 : BitVec (24 : ℕ)), (15731968 : BitVec (24 : ℕ)), (5689661 : BitVec (24 : ℕ))] ∧         x1.getD (23 : ℕ) (0 : BitVec (24 : ℕ)) = (4095 : BitVec (24 : ℕ)) ∧           ((0 : BitVec (24 : ℕ)) :: x1).Nodup ∧             ∀ (x2 : ℕ),               (0 : ℕ) < x2 →                 x2 < (15 : ℕ) →                   have x5 : BitVec (24 : ℕ) := x1.getD ((9 : ℕ) + x2) (0 : BitVec (24 : ℕ));                   x5 = (16777215 : BitVec (24 : ℕ)) ∨ ∃ (x6 : BitVec (24 : ℕ)) (x7 : BitVec (24 : ℕ)), x6 ∈ List.take ((9 : ℕ) + x2) x1 ∧ x7 ∈ List.take ((9 : ℕ) + x2) x1 ∧ (x5 = x6 &&& x7 ∨ x5 = x6 ||| x7) := by
  rintro ⟨x1, hlen, htake, hlast, hnd, hstep⟩
  have hnd1 : x1.Nodup := (List.nodup_cons.mp hnd).2
  have h0 : (0 : BitVec 24) ∉ x1 := (List.nodup_cons.mp hnd).1
  have hf : ∀ i, i < 24 → ∃ h : i < x1.length, x1.getD i 0 = x1[i] := by
    intro i hi
    have h : i < x1.length := by omega
    exact ⟨h, by simp [List.getD_eq_getElem?_getD, h]⟩
  have hinj : ∀ i j, i < 24 → j < 24 → x1.getD i 0 = x1.getD j 0 → i = j := by
    intro i j hi hj he
    obtain ⟨h1, e1⟩ := hf i hi
    obtain ⟨h2, e2⟩ := hf j hj
    rw [e1, e2] at he
    exact (List.Nodup.getElem_inj_iff hnd1).mp he
  have hmem : ∀ i, i < 24 → x1.getD i 0 ∈ x1 := by
    intro i hi
    obtain ⟨h1, e1⟩ := hf i hi
    rw [e1]; exact List.getElem_mem h1
  have htk : ∀ (n : ℕ) (y : BitVec 24), y ∈ x1.take n → ∃ i, i < n ∧ i < 24 ∧ y = x1.getD i 0 := by
    intro n y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hy
    have hj' : j < n ∧ j < 24 := by rw [hlen] at hj; omega
    obtain ⟨h1, e1⟩ := hf j hj'.2
    exact ⟨j, hj'.1, hj'.2, e1.symm⟩
  have hbase : ∀ i, i < 10 → (x1.getD i 0).toNat ∈ base10 := by
    intro i hi
    obtain ⟨h1, e1⟩ := hf i (by omega)
    apply take10_mem
    rw [← htake, e1]
    exact List.mem_take_iff_getElem.mpr ⟨i, by rw [hlen]; omega, rfl⟩
  have key : ∀ j, j ≤ 14 → ∃ s : List ℕ, Tr false s ∧ s.length ≤ j ∧
      (∀ i, i < j → (x1.getD (10 + i) 0).toNat ∈ s ∨ x1.getD (10 + i) 0 = 16777215) ∧
      (∀ y ∈ s, ∃ i, i < j ∧ y = (x1.getD (10 + i) 0).toNat) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨[], Tr.nil, le_rfl, fun i hi => absurd hi (Nat.not_lt_zero i), fun y hy => by simp at hy⟩
    | succ j ih =>
      intro hj
      obtain ⟨s, hs, hl, h1, h2⟩ := ih (by omega)
      have hstepj : x1.getD (10 + j) 0 = 16777215 ∨ ∃ x6 x7 : BitVec 24,
          x6 ∈ x1.take (10 + j) ∧ x7 ∈ x1.take (10 + j) ∧
          (x1.getD (10 + j) 0 = x6 &&& x7 ∨ x1.getD (10 + j) 0 = x6 ||| x7) := by
        have h := hstep (j + 1) (by omega) (by omega)
        have e9 : 9 + (j + 1) = 10 + j := by omega
        rw [e9] at h
        exact h
      by_cases hones : x1.getD (10 + j) 0 = 16777215
      · refine ⟨s, hs, by omega, ?_, ?_⟩
        · intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · exact h1 i hi
          · exact Or.inr hones
        · intro y hy
          obtain ⟨i, hi, e⟩ := h2 y hy
          exact ⟨i, by omega, e⟩
      · obtain ⟨x6, x7, h6, h7, hop⟩ := hstepj.resolve_left hones
        have hop_mem : ∀ y : BitVec 24, y ∈ x1.take (10 + j) → y.toNat ∈ base12 ++ s := by
          intro y hy
          obtain ⟨i, hi, hi24, rfl⟩ := htk _ y hy
          by_cases h10 : i < 10
          · exact List.mem_append_left _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hbase i h10)))
          · obtain ⟨i', rfl⟩ : ∃ i', i = 10 + i' := ⟨i - 10, by omega⟩
            rcases h1 i' (by omega) with h | h
            · exact List.mem_append_right _ h
            · rw [h]; exact List.mem_append_left _ (by decide)
        refine ⟨s ++ [(x1.getD (10 + j) 0).toNat], ?_, by simp; omega, ?_, ?_⟩
        · refine Tr.snoc s _ hs (BitVec.isLt _) ?_ ?_
          · intro d hd
            show Nat.beq _ d = false
            rw [beq_false_iff]
            intro he
            rcases List.mem_append.mp hd with hd | hd
            · rcases mem12 hd with hd | hd | hd
              · apply h0
                have : x1.getD (10 + j) 0 = 0 := BitVec.eq_of_toNat_eq (by rw [he, hd]; rfl)
                rw [← this]; exact hmem _ (by omega)
              · exact hones (BitVec.eq_of_toNat_eq (by rw [he, hd]; rfl))
              · obtain ⟨hb1, hb2⟩ := base10_mem hd
                rw [← htake] at hb1
                obtain ⟨i, hi, hi24, e⟩ := htk _ _ hb1
                have : x1.getD (10 + j) 0 = x1.getD i 0 := by
                  rw [← e]; exact BitVec.eq_of_toNat_eq (by rw [he, hb2])
                have := hinj _ _ (by omega) hi24 this
                omega
            · obtain ⟨i, hi, e⟩ := h2 d hd
              have : x1.getD (10 + j) 0 = x1.getD (10 + i) 0 :=
                BitVec.eq_of_toNat_eq (by rw [he, e])
              have := hinj _ _ (by omega) (by omega) this
              omega
          · refine ⟨x6.toNat, hop_mem x6 h6, x7.toNat, hop_mem x7 h7, ?_⟩
            rcases hop with h | h
            · left; rw [h, BitVec.toNat_and]
            · right; rw [h, BitVec.toNat_or]
        · intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · rcases h1 i hi with h | h
            · exact Or.inl (List.mem_append_left _ h)
            · exact Or.inr h
          · exact Or.inl (List.mem_append_right _ (List.mem_singleton.mpr rfl))
        · intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · obtain ⟨i, hi, e⟩ := h2 y hy
            exact ⟨i, by omega, e⟩
          · exact ⟨j, Nat.lt_succ_self j, List.mem_singleton.mp hy⟩
  obtain ⟨s, hs, hl, h1, _⟩ := key 14 le_rfl
  refine no_trace hc hs hl ?_
  have e : x1.getD (10 + 13) 0 = 4095 := hlast
  rcases h1 13 (by omega) with h | h
  · rw [e] at h; exact h
  · rw [e] at h; exact absurd h (by decide)

end PEqualNP.Outside.L_meta_3420

theorem PEqualNP.Outside.L_meta_3420 :
    ¬∃ (x1 : List (BitVec (24 : ℕ))),     x1.length = (24 : ℕ) ∧       List.take (10 : ℕ) x1 = [(5521457 : BitVec (24 : ℕ)), (8532035 : BitVec (24 : ℕ)), (3227782 : BitVec (24 : ℕ)), (430348 : BitVec (24 : ℕ)), (11083800 : BitVec (24 : ℕ)), (113184 : BitVec (24 : ℕ)), (902208 : BitVec (24 : ℕ)), (13501056 : BitVec (24 : ℕ)), (15731968 : BitVec (24 : ℕ)), (5689661 : BitVec (24 : ℕ))] ∧         x1.getD (23 : ℕ) (0 : BitVec (24 : ℕ)) = (4095 : BitVec (24 : ℕ)) ∧           ((0 : BitVec (24 : ℕ)) :: x1).Nodup ∧             ∀ (x2 : ℕ),               (0 : ℕ) < x2 →                 x2 < (15 : ℕ) →                   have x5 : BitVec (24 : ℕ) := x1.getD ((9 : ℕ) + x2) (0 : BitVec (24 : ℕ));                   x5 = (16777215 : BitVec (24 : ℕ)) ∨ ∃ (x6 : BitVec (24 : ℕ)) (x7 : BitVec (24 : ℕ)), x6 ∈ List.take ((9 : ℕ) + x2) x1 ∧ x7 ∈ List.take ((9 : ℕ) + x2) x1 ∧ (x5 = x6 &&& x7 ∨ x5 = x6 ||| x7) :=
  PEqualNP.Outside.L_meta_3420.orig_sound PEqualNP.Outside.L_meta_3420.noStart.toH
