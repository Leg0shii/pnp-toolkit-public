# Techniques and templates
- Copy, don't invent: find an accepted sibling (same predicate/graph) in merged PRs, swap the data, credit it in a
  top comment ("same repository, Apache-2.0"). Outside files cannot be imported, so copy the lemmas in.
- LRAT library (upstream PEqualNP.Library.LRAT): Checker (checkW, checkW_sound, unpack), LinkN, LinkN2
  (enc2, size_of_unsat2, valid_ofCirc). Certificate = DRUP from pysat (with_proof=True) turned into RUP-hinted
  steps (vgen.drup_to_steps), packed into hex words of W bits, checked by `decide +kernel`.
- Compact variables (k-sandhu): renumber enc2 variables to the rows actually used; cuts file size ~2x.
- Try several solvers (cd, cd19, g4, lgl) and keep the smallest proof.
- Big kernel work: many small `decide +kernel` theorems, not one; BitVec words for truth tables; pair compression
  (positive row, negative row); symmetry row maps; gate elimination by slices with proven smaller bounds (7567).
- Per-gate wire invariants (step/fold_len/fold_pre + take-induction) close many circuit cut children quickly.
- Monotone functions: right on minimal-true and maximal-false points suffices for AND/OR circuits.
- False existence claims: keep minimal one-columns and maximal zero-columns, then the class-rule table often
  closes in a few states.
