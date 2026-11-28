# One-NOT 7-vertex positives, pre-solved (w8, 10856 live-wire shape)
Key = canonical edge form: the lexicographically smallest sorted edge list over all 5040 vertex relabelings,
written "a-b_c-d_..." with a<b (gen.canon(E) returns (key, perm), perm[v] = canonical label of v).
Files per key:
  <key>.pkl  : pickled solution {m, order, nb, nlift, res} in canonical labels, or {fail: reason}.
  <key>.lean : compiled-shape Lean file for the canonical labeling (namespace L_meta_PRE), for validation only.
At posting: `GAPS=gaps.json PRESOLVED=<this dir> python3 team/notgate/gen.py L-meta-N out.lean`
  -> finds the .pkl by canon(posted edges), relabels to the posted vertex order, emits the file (<1 s, no search).
  A {fail} entry makes gen.py exit non-zero at once (do not attempt).
Still needed per posting: nothing else (statement, witness and relabel are computed from the posted statement).
