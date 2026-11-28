# Dead ends (measured; revisit only with a new idea)
- Table LRAT route for ¬RepSize at s >= 10 (branch table-lrat, table/LRAT_NOTES.md): enc2 has 34k clauses and the
  kernel spends 221 s just on its length; hard cubes take > 20 s each in CaDiCaL. Far over the CI budget.
- HasCircuitSize 6 value steps (k10-19): lower-bound certificates far over 512 KB.
- Res witness ladder: likely false; dropped.
- G11 family (>= 22 gates): class-rule table ~50x per gate; formula-system SAT undecided after 2 h.
- Petersen-18 (L-meta-7181): refutations 7-10x over budget even with splits.
- Heawood SAT leaves (L-meta-5343): certificates far over 512 KB.
- Table 1a 10-vs-9 rows: 9-gate lower bound needs LRAT far too big.
- L-meta-651: not relevant to P vs NP and not feasible on one PC.
- Algorithm-search program (L-alg-*): dormant.
