
theorem branch_labels {m n q r : Nat} (reads : Fin m → Fin m → Prop)
    (forward : ∀ {a b}, reads a b → a < b)
    (inputWire : Fin n → Fin m) (outputWire : Fin q → Fin m)
    (outInjective : Function.Injective outputWire)
    (sinks : ∀ j w, ¬ reads (outputWire j) w)
    (sel : Fin r → Fin n)
    (reachable : ∀ i, ∃ j k : Fin q, j ≠ k ∧ ReflTransGen reads (inputWire (sel i)) (outputWire j) ∧
      ReflTransGen reads (inputWire (sel i)) (outputWire k))
    (val : (Fin n → Bool) → Fin m → Bool)
    (onInput : ∀ x i, val x (inputWire i) = x i)
    (localStep : ∀ x y b, (∀ i, inputWire i ≠ b) → val x b ≠ val y b →
      ∃ a, reads a b ∧ val x a ≠ val y a)
    (separation : ∀ i j : Fin r, i ≠ j → ∃ rows : Fin 4 → Fin n → Bool,
      (∀ a b k, k ≠ sel i → k ≠ sel j → rows a k = rows b k) ∧
      Function.Injective (fun a => fun d : Fin q => val (rows a) (outputWire d))) :
    ∃ label : Fin r → Fin m, Function.Injective label ∧ ∀ i, Branches reads (label i) := by
  classical
  let label (i : Fin r) := Classical.choose (exists_boundary reads forward (inputWire (sel i)))
  have boundary (i : Fin r) := Classical.choose_spec (exists_boundary reads forward (inputWire (sel i)))
  have route (i : Fin r) : ReflTransGen (Follow reads) (inputWire (sel i)) (label i) := (boundary i).2
  have branches (i : Fin r) : Branches reads (label i) := by
    rcases (boundary i).1 with fork | dead
    · exact fork
    · obtain ⟨j, k, hjk, pathJ, pathK⟩ := reachable i
      have atJ := dead_only_self dead (through (route i) (sinks j) pathJ)
      have atK := dead_only_self dead (through (route i) (sinks k) pathK)
      exact (hjk (outInjective (atJ.symm.trans atK))).elim
  refine ⟨label, ?_, branches⟩
  intro i j equal
  by_contra hij
  obtain ⟨rows, unchanged, distinct⟩ := separation i j hij
  have cutInj : Function.Injective (fun a : Fin 4 => val (rows a) (label i)) := by
    intro a b sameCut
    apply distinct
    funext d
    by_contra hd
    obtain ⟨p, different, path⟩ := trace_avoiding forward (localStep (rows a) (rows b)) sameCut hd
    have pIn : p = sel i ∨ p = sel j := by
      by_contra! h
      apply different
      rw [onInput, onInput]
      exact unchanged a b p h.1 h.2
    rcases pIn with hpi | hpj
    · have pathI : ReflTransGen (Avoid reads (label i)) (inputWire (sel i)) (outputWire d) := by
        simpa only [hpi] using path
      have atCut := cannot_avoid (route i) (sinks d) pathI
      apply different
      rw [hpi, atCut]
      exact sameCut
    · have pathJ : ReflTransGen (Avoid reads (label j)) (inputWire (sel j)) (outputWire d) := by
        simpa only [hpj, equal] using path
      have atCut := cannot_avoid (route j) (sinks d) pathJ
      apply different
      rw [hpj, atCut, ← equal]
      exact sameCut
  have count : 4 ≤ 2 := by
    simpa using Fintype.card_le_of_injective (fun a : Fin 4 => val (rows a) (label i)) cutInj
  omega

end Route

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity Relation

theorem sums_size (C : Circuit) (o : Fin @K@ → ℕ) (legal : FanInTwo C)
    (correct : ∀ x j, Network.value C o x (Network.out C j) = sp x j) :
    @B@ ≤ C.gates.length := by
  classical
  have reachesRaw (i : Fin @N@) (j : Fin @K@) (row : Fin @N@ → Bool)
      (different : sp (Function.update row i false) j ≠ sp (Function.update row i true) j) :
      ReflTransGen (Network.raw C o) (Network.inp C i) (Network.out C j) := by
    let x := Function.update row i false
    let y := Function.update row i true
    have diff : Network.value C o x (Network.out C j) ≠ Network.value C o y (Network.out C j) := by
      simpa only [correct] using different
    obtain ⟨k, changed, path⟩ := Route.trace (reads := Network.raw C o) (inputWire := Network.inp C) Network.raw_before
      (fun b h => Network.raw_difference x y b (fun l e => h l e.symm)) diff
    have hk : k = i := by
      by_contra hn
      apply changed
      simp only [Network.inp_value, x, y, Function.update_of_ne hn]
    simpa only [hk] using path
  have inputAlive (i : Fin @N@) : Network.alive C o (Network.inp C i) :=
    ⟨affectOut i, reachesRaw i (affectOut i) (spRow (affectRow i)) (affectSamples i)⟩
  have reach (i : Fin @F@) : ∃ j k : Fin @K@, j ≠ k ∧
      ReflTransGen (Network.liveRead C o) (Network.inp C (sel i)) (Network.out C j) ∧
      ReflTransGen (Network.liveRead C o) (Network.inp C (sel i)) (Network.out C k) :=
    ⟨forkOut₀ i, forkOut₁ i, (forkSamples i).1,
      Network.raw_to_live_path (reachesRaw (sel i) _ _ (forkSamples i).2.1) (Network.out_always_alive C o _),
      Network.raw_to_live_path (reachesRaw (sel i) _ _ (forkSamples i).2.2) (Network.out_always_alive C o _)⟩
  let val (x : Fin @N@ → Bool) (a : Network.Slot C) : Bool :=
    if Network.alive C o a then Network.value C o x a else false
  have input (x : Fin @N@ → Bool) (i : Fin @N@) : val x (Network.inp C i) = x i := by
    simpa only [val, if_pos (inputAlive i)] using Network.inp_value C o x i
  have output (x : Fin @N@ → Bool) (j : Fin @K@) : val x (Network.out C j) = sp x j := by
    simpa only [val, if_pos (Network.out_always_alive C o j)] using correct x j
  have localStep (x y : Fin @N@ → Bool) (b : Network.Slot C)
      (nonInput : ∀ i, Network.inp C i ≠ b) (different : val x b ≠ val y b) :
      ∃ a, Network.liveRead C o a b ∧ val x a ≠ val y a := by
    by_cases aliveB : Network.alive C o b
    · have hd : Network.value C o x b ≠ Network.value C o y b := by
        simpa only [val, if_pos aliveB] using different
      obtain ⟨a, step, changes⟩ := Network.raw_difference x y b
        (fun i e => nonInput i e.symm) hd
      have liveStep : Network.liveRead C o a b := ⟨step, aliveB⟩
      have aliveA := Network.live_read_source liveStep
      exact ⟨a, liveStep, by simpa only [val, if_pos aliveA] using changes⟩
    · simp [val, aliveB] at different
  have separated (i j : Fin @F@) (hne : i ≠ j) : ∃ rows : Fin 4 → Fin @N@ → Bool,
      (∀ a b k, k ≠ sel i → k ≠ sel j → rows a k = rows b k) ∧
      Function.Injective (fun a => fun d : Fin @K@ => val (rows a) (Network.out C d)) := by
    refine ⟨pairInput (sel i) (sel j) (spRow (pairRows i j)), ?_, ?_⟩
    · intro a b k hi hj
      rw [pairInput_other _ _ k _ a hi hj, pairInput_other _ _ k _ b hi hj]
    · intro a b same
      apply pairSeparates i j hne
      funext d
      simpa only [output] using congrFun same d
  obtain ⟨label, injective, branches⟩ :=
    Route.branch_labels (Network.liveRead C o) Network.live_before (Network.inp C) (Network.out C)
      (Network.out_inj C) Network.from_out_impossible sel reach val input localStep separated
  exact Network.enoughSlots C o legal inputAlive label injective (by
    intro i
    obtain ⟨a, b, ra, rb, ne⟩ := branches i
    exact ⟨a, b, ne, ra, rb⟩)

end PEqualNP.Outside.@NS@

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Outside.@NS@ in
theorem PEqualNP.Outside.@NS@ :
    @STMT@ := by
  rintro ⟨C, o, legal, budget, correct⟩
  have truth (x : Fin @N@ → Bool) (j : Fin @K@) : Network.value C o x (Network.out C j) = sp x j := by
    rw [Network.out_value]
    fin_cases j
@CASES@
  have minimum := sums_size C o legal truth
  change C.gates.length ≤ @S@ at budget
  omega
