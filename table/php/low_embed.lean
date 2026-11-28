theorem lin_inj {V : Type} [DecidableEq V] : Function.Injective (fun l : V × Bool => (({l.1} : Finset V), l.2)) := by
  rintro ⟨a, s⟩ ⟨b, t⟩ h
  simp only [Prod.mk.injEq, Finset.singleton_inj] at h
  exact Prod.ext h.1 h.2

theorem embed {V : Type} [DecidableEq V] (F : Set (Clause V)) {π : List (Clause V)} (h : IsDerivation F π) :
    IsLinDerivation ((fun C => linOfClause C) '' F) (π.map linOfClause) := by
  induction h with
  | nil => exact IsLinDerivation.nil
  | @ax π C _ hC ih => exact IsLinDerivation.ax ih ⟨C, hC, rfl⟩
  | @res π C D R _ hC hD hr ih =>
    refine IsLinDerivation.res ih (List.mem_map.2 ⟨D, hD, rfl⟩) (List.mem_map.2 ⟨C, hC, rfl⟩) ?_
    obtain ⟨v, h1, h2, rfl⟩ := hr
    refine ⟨{v}, Finset.mem_image.2 ⟨(v, false), h2, rfl⟩, Finset.mem_image.2 ⟨(v, true), h1, rfl⟩, ?_⟩
    unfold linOfClause
    rw [Finset.image_union, Finset.image_erase lin_inj, Finset.image_erase lin_inj, Finset.union_comm]

