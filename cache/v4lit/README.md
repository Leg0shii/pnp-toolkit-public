# Presolved HasLitSize 4 value steps
- lit_<T>.lean.xz: full file for `Represents.HasLitSize 4 (table T) K ∧ ∀ t, ... → K ≤ t`; module V_meta_999999__k<K>.
  Use: xz -d, sed "s/V_meta_999999__k/V_meta_<N>__k/g", check K == posted value.
- index.json: {"lit_<T>": {"K":K,"bytes":B,"s":secs} | {"none": reason}}. none "None" = lit size > 6 or < 2 (out of family), "k6-deferred" = pass 2 pending.
- Universe: the 3,984 permutation-class reps (min T under input permutation); all 266 posted 4-input tables so far are such reps.
- Made with table/vgen.py (K<=5) and table/vks/vks.py (K=6) via watch/families/value.py _lit, gid L-meta-999999.
