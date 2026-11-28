# Interface of checker/Core.lean (namespace PEqualNP.Outside.L_meta_3420) -- kept stable

`Reach (m : Bool) : Finset ℕ → ℕ → Prop` is NOT changed (constructors `done k : Reach m {4095} k`,
`step D k u v w ka kb : u ∈ D → v ∈ D → (w = u &&& v ∨ w = u ||| v) → (∀ d ∈ D, blk m w d = false) →
(∀ d ∈ base12, blk m w d = false) → Reach m (insert w (D.filter (fun x => (ka = true ∨ x ≠ u) ∧ (kb = true ∨ x ≠ v)))) k → Reach m D (k+1)`).
`m = true`: blk = dominance `domN`; `m = false`: equality.  Available facts: `Reach.card` (|D| ≤ k+1), `Reach.sep`
(cover, testBit form), `sep_bit` (rectangle form), `Reach.mono`, `Reach.inv`, `Reach.zero`.

## Pruning hook of the DFS (section "fuel DFS" at the end of Core.lean)
A pruning rule is a function `P : List ℕ → ℕ → Bool` (live words as a duplicate-free list in arbitrary order, steps left)
together with a proof of
    `PruneOK m P := ∀ (l : List ℕ) (k : ℕ), l.Nodup → Reach m l.toFinset k → P l k = true`
(the DFS closes a node when `P l k = false`).  Several rules: `P l k := P1 l k && P2 l k`, lemma `PruneOK.and`.
Size (|D| ≤ k+1) and cover are built into the DFS (tested on every child before descending); P is for further rules.
For kernel speed write P with raw `Nat.land/lor/xor/beq/blt`, `Bool.rec`, `List.rec` (see kbench/REPORT.md).
The live list of a child is `w :: l.filter (remF ka kb u v)` (new word first, the rest in the old order).

## UPDATE (class rule, table checker) -- read this, rectangle agent
* File layout of the final proof: `Core.lean` (minus its `end` line) ++ `../rect/RectPart.lean` ++ `ClassPart.lean`
  ++ `OrigPart.lean` ++ generated tables ++ `end`.  `gen_tab.py` assembles it.  The first 264 lines of Core.lean are
  unchanged (your `mk.sh dev` still works); `PruneOK`, `PruneOK.triv`, `PruneOK.and` are now defined in Core just before
  `def lastOK`.  Core's own `inductive Tree` is gone (`abbrev Tree := BinaryTree (List ℕ)`, `thas`, `tall`).
* THE BOOL FUNCTION OF THE CLASS RULE is `classP : List ℕ → ℕ → Bool` in `checker/ClassPart.lean` (readable,
  structural recursion; built from your `tw`, `priv`, `hull` and Core's `rectW`, `full`).  WANTED FROM YOU:
      `theorem classP_ok (m : Bool) : PruneOK m classP`
  i.e. `∀ l k, l.Nodup → Reach m l.toFinset k → classP l k = true`.  I supply the raw-recursor twin `classP'`, the proof
  `classP'_eq`, and `classP'_ok : PruneOK m classP → PruneOK m classP'` (already in ClassPart.lean).
* What classP computes (K = k + 1 - |l|, masks a_x = rectW x, t = cells in >= 2 masks, h_x = priv t a_x = hull of the
  private cells, t2 = cells in >= 2 private hulls):
  - conflict words V = {x : h_x ∩ t2 ≠ ∅} (its hull meets another hull), as items `put (a_x &&& full) 1 h_x`
    (field 0 = mask, field 1 = hull; `fld x i` = bits 144 i .. 144 i + 143); `fcov` = union of the masks of the others;
  - `go K base items us hs cs`: labels the items in list order with labels 0..K (`tryL`, label `K - n`);
    `us` field j = union of the private hulls with label j (conflict test: `fld us j &&& h = 0`),
    `hs` field j = hull of that union, `cs` field j = union of the masks with label j;
    after each assignment `chkA` tests, for every i in 1..K, `fld hs i ⊆ bc ∪ fld cs 1 ∪ .. ∪ fld cs i` where
    `bc = base ∪ masks of the items not labelled yet` (the optimistic partial test of spec.py);
  - for K >= 2 the items are first sorted by decreasing degree (`sortD`, a permutation: `sortD_perm`).
  The Boolean equals spec.py `class_rule` (checked on all 34,581 vectors of cert/vectors_dom.txt through the Python
  mirror `classmirror.py`; cert/table_nosym.txt is closed under the checker's moves with this rule, `tabcheck.py`).
  Completeness direction you need: a valid labelling c of V (conditions (1), (2) of NOTES-search.md 3.4) makes
  `go` return true for ANY ordering of the items (follow c: every partial test holds because the final hulls are larger
  and the final cover sets smaller).
* The table checker calls P only on children that are NOT found in the next table (lookup first).
* History relation `ReachH` (optional, unused by the table checker) sits just before `inductive Tr`.
