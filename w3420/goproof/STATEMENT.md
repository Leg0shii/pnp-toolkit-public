# (B) "valid labelling => the checker's Bool search returns true" -- DONE (goproof/GoPart.lean, GoPartB.lean)

Namespace PEqualNP.Outside.L_meta_3420.  `ValidLab` is the definition of rect/ClassPartA.lean (UNCHANGED,
agreed target of (A): `reach_validLab : l.Nodup → Reach m l.toFinset k → ∃ c, ValidLab l (k+1-|l|) c`).

File order: Core (minus `end`) ++ rect/RectPart ++ rect/ClassPartA ++ checker/ClassPart ++ goproof/GoPart
++ goproof/GoPartB ++ ... ++ `end`.  (`goproof/mk.sh full` builds goproof/Full.lean this way; ClassPartB is not
needed.)  GoPart only needs the readable part of ClassPart, GoPartB needs `classP'_eq`.

```lean
def privH (l : List ℕ) (x : ℕ) : ℕ := priv (tw (l.map rectW) 0 0) (rectW x)          -- H(x)
def t2Of (l : List ℕ) : ℕ := tw ((l.map rectW).map (priv (tw (l.map rectW) 0 0))) 0 0
def isConf (l : List ℕ) (x : ℕ) : Prop := Nat.land (privH l x) (t2Of l) ≠ 0           -- x in V

/-- NOTES-search.md 3.4 for the data classP computes (weakest hypothesis under which the search succeeds). -/
structure ClassLab (l : List ℕ) (K : ℕ) (c : ℕ → ℕ) : Prop where
  le : ∀ x ∈ l, isConf l x → c x ≤ K
  ne : l.Pairwise (fun x y => isConf l x → isConf l y → c x = c y →
        Nat.land (privH l x) (privH l y) = 0)
  cov : ∀ i U : ℕ, 1 ≤ i → i ≤ K →
        (∀ r, U.testBit r = true → ∃ x ∈ l, isConf l x ∧ c x = i ∧ (privH l x).testBit r = true) →
        ∀ q, (hull U).testBit q = true →
        ∃ y ∈ l, (rectW y).testBit q = true ∧ (isConf l y → 1 ≤ c y ∧ c y ≤ i)

theorem ValidLab.classLab (hnd : l.Nodup) (h : ValidLab l K c) : ClassLab l K c
theorem go_complete (K base : ℕ) (all : List (ℕ × ℕ)) (its : List ℕ)     -- all = (item, label) pairs
    (hperm : its.Perm (all.map Prod.fst)) (hK : ∀ p ∈ all, p.2 ≤ K)
    (h1 : all.Pairwise (fun p r => p.2 = r.2 → Nat.land (fld p.1 1) (fld r.1 1) = 0))
    (h2 : ∀ i, 1 ≤ i → i ≤ K → ∀ q,
      (∃ U : ℕ, (∀ r, U.testBit r = true → ∃ p, p ∈ all ∧ p.2 = i ∧ (fld p.1 1).testBit r = true) ∧
        (hull U).testBit q = true) →
      base.testBit q = true ∨ ∃ p, p ∈ all ∧ 1 ≤ p.2 ∧ p.2 ≤ i ∧ (fld p.1 0).testBit q = true) :
    go K base its 0 0 0 = true
theorem classP_of_classLab (l k c) (h : ClassLab l (Nat.sub (Nat.succ k) l.length) c) : classP l k = true
theorem classP_of_validLab (l k c) (hnd : l.Nodup)
    (h : ValidLab l (Nat.sub (Nat.succ k) l.length) c) : classP l k = true
theorem classP'_of_validLab (l k c) (hnd : l.Nodup)
    (h : ValidLab l (Nat.sub (Nat.succ k) l.length) c) : classP' l k = true
theorem classP'_sound (m : Bool) : PruneOK m classP'        -- = classP'_of_validLab ∘ reach_validLab
theorem classP_sound (m : Bool) : PruneOK m classP
```

Notes
* Only clauses 1-3 of `ValidLab` are used (label bound, disjoint hulls within a label, cover); `l.Nodup` is
  needed to turn the `x ≠ y` clause into `List.Pairwise`.
* No fact about `hull` beyond `hull_spec` (bits < 144) is used: the invariant of `go` is "every bit of field j
  of `hs` is a bit of `hull U` for some U inside the final class j", which is exactly the shape of clause 3.
* No special K = 0 branch exists in classP (label 0 only; a valid labelling then has pairwise disjoint hulls);
  the K >= 2 sort is handled by `sortD_perm` + `perm_map_lift`.
