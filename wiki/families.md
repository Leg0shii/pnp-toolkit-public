# Step families
| Family | Shape | How | Where |
|---|---|---|---|
| Value steps (atlas) | `HasCircuitSize 4 f @@VALUE@@ ∧ ∀ t ...`, file V_meta_N__kK | SAT upper circuit + DRUP lower bound checked by checkW, LinkN2.size_of_unsat2 | watch/families/value.py → table/vcirc.py |
| Value steps, literal size | `HasLitSize 4 ...` | K=6: k-sandhu compact (PR 14959, V_meta_9718); K 2-5: V_meta_9726 shape | table/vks/vks.py, table/vgen.py |
| Value steps, 6 inputs | `HasCircuitSize 6 ...` (k10-19) | certificates exceed 512 KB: skipped | |
| RepSizeAtMost witness | `RepSizeAtMost (n-by-n mask) s` | SAT monotone circuit, witness file | circtable rep_wit |
| ¬RepSize 5x5 at 10 | `¬ RepSizeAtMost (Fin 5 mask) 10` | swap mask into accepted L-meta-9460 | circtable rep_neg55 |
| HasCircuitSize witness | `HasCircuitSize n f s` | SAT AND/OR/NOT circuit | circtable circ_wit |
| Cut children | "Step k of n of a checked cut of L-meta-X" | prove ahead from the open reduction PR | pre/scrape.py, families/preproof.py |
| PHP refutation rows (Res, Res(⊕), m=n+1) | `∃ π ... PHP m n ... ≤ K` / `¬ (...)` | K ≥ construction (19/58/157/401): certificate for k-sandhu's chkR/chkL; K ≤ 2·axioms−1: Hit lower bound. Middle rows unknown | watch/families/phpref.py → table/php/phpgen.py |
| CYCLE_n no-circuit rows | `¬ RepSizeAtMost (ring of 2n squares, Fin 3n) K` | k-sandhu's parametric L-meta-10055, valid for K ≤ 7n−2 | watch/families/cyclerep.py |
| PHP / CDCL / cutting planes / bit-PHP | other pigeonhole tables | not automated | |
| Exists-circuit claims | "exists program/circuit <= s" | gen/csearch `cs`: CLOSED means false; prove the negation twin | gen/csearch |
False side of a table pair: the generator finds nothing (NOGEN). Weight-1 steps are stood down.
| Already proved on main | posted statement = last theorem of an accepted L_*.lean (reduction children often copy lemmas) | reuse the accepted file, renamed (fingerprint + normalised text or rfl) | watch/families/mainmatch.py |
