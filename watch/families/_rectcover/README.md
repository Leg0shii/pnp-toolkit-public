# LP-weight rectangle-cover lower bounds (w7). Accepted: L-meta-10046, L-meta-10052.
For a "takes more than k" row (statement starts `¬ (∃ L : List (Finset (Fin n) × Finset (Fin m))`):
  GAPS=/path/gaps.json OUT=/dir python3 genlp.py L-meta-N [D=1000] [depth=7]
- lp.py solves the fractional cover LP over all maximal rectangles (scipy/HiGHS). Works only if LP > k; otherwise genlp asserts.
- Weights are floor(x*D); asserts every maximal rectangle <= D and total > k*D (raise D if total fails).
- Lean: row-subset search wCheck with monotone pruning, split into 2^depth decide +kernel theorems (depth 7: ~7 GB peak, 18-52 s on 16x16/17x17; unsplit used 11 GB and the checker OOM'd).
- Colour (testBit = true/false) is parsed from the statement.
- Cost: LP on 25x30 / 31x31 rows takes over 400 s (many maximal rectangles); 13x13..17x17 take seconds.
