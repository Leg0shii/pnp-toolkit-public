# L-meta-3420 cube / search log

Target: the `search` hypothesis of PR #6816 (R_meta_3420_1): no dominance-free AND/OR trace of <= 14 steps over
B = 0 :: ones :: 10 base words that contains 4095.

| id | constraint | solver | runtime | result | log |
|----|-----------|--------|---------|--------|-----|
| dp-all | whole statement (roots: 9 inputs, 9 inputs + w9; live-set DP, 4 symmetries) | search/dp.cpp (own exhaustive DP, not SAT) | 2.7 s (16 threads) | no trace (UNSAT), 1,783,884 states | search/dp14.log |
| dp-15  | sanity: 15 steps from the 10 base words (must be SAT: 16-gate circuits exist) | search/dp.cpp | 27 s | FOUND (15 final states) | search/dp15.log |
| dp-all-nosym | whole statement, no symmetry reduction | search/dp.cpp | 12 s (8 threads) | no trace (UNSAT), 7,073,757 states | search/dp14_nosym.log |
| dp-orig | ORIGINAL L-meta-3420 statement (Nodup only, no dominance; all-ones can never be read) | search/dp_orig.cpp | 5 s (14 threads) | no list (UNSAT), 2,530,625 states | search/dp_orig14.log |
| dfs-all | whole statement, DFS without memo, canonical step order, dominance against the whole history | search/dfs.cpp | 4 s / 3 s | none; 38.2M nodes (root 10), 26.2M (root 9) | - |
| dpm-all | whole statement, multiplicity-first DP with rectangle + bipartite tests, 4 symmetries | search/dpm.cpp | 0.1 s | none; 72,236 states (n=14), 3,829 (n=13) | - |
| xval | 37 random small targets: min #steps by the DP vs plain SAT on the literal trace statement | search/xval.py, search/xval2.py + kissat | seconds | 37/37 agree (14 easy + 23 edge-set targets, up to 7 steps) | search/xval2_*.log |
| sat-n5 | literal CNF, exactly 5 steps, last = 4095 | kissat 4.0.4 | 0.09 s | UNSAT | - |
| sat-n8 | literal CNF, exactly 8 steps, last = 4095 | kissat 4.0.4 | 116 s | UNSAT | - |
| sat-n9 | literal CNF, exactly 9 steps | kissat 4.0.4 | see final line of this file | | sat/s9.out |
| sat-n14 | literal CNF, exactly 14 steps (the real instance) | kissat 4.0.4 | see final line of this file | | sat/s14.out |

Cubes: one row per orbit (under the 4 automorphisms fixing {0,3}) of the first move of the live-set run;
all 44 are UNSAT by the DP with 13 steps left (the cubes overlap, their state counts add up to 9.2M).
| c000 | root9: x0 AND x1, keep x0 x1 ; root9: x0 AND x5, keep x0 x5 ; root9: x2 AND x3, keep x2 x3 ; root9: x3 AND x8, keep x3 x8 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.47 s | UNSAT (273171 states) | - |
| c001 | root9: x0 OR x1, keep x0 x1 ; root9: x0 OR x5, keep x0 x5 ; root9: x2 OR x3, keep x2 x3 ; root9: x3 OR x8, keep x3 x8 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.22 s | UNSAT (116248 states) | - |
| c002 | root9: x0 OR x2, keep x0 x2 ; root9: x0 OR x8, keep x0 x8 ; root9: x1 OR x3, keep x1 x3 ; root9: x3 OR x5, keep x3 x5 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.35 s | UNSAT (191265 states) | - |
| c003 | root9: x0 AND x4, keep x0 x4 ; root9: x3 AND x4, keep x3 x4 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.67 s | UNSAT (388185 states) | - |
| c004 | root9: x0 OR x4, keep x0 x4 ; root9: x3 OR x4, keep x3 x4 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.15 s | UNSAT (83385 states) | - |
| c005 | root9: x0 OR x6, keep x0 x6 ; root9: x0 OR x7, keep x0 x7 ; root9: x3 OR x6, keep x3 x6 ; root9: x3 OR x7, keep x3 x7 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.35 s | UNSAT (194223 states) | - |
| c006 | root9: x1 AND x2, keep x1 x2 ; root9: x5 AND x8, keep x5 x8 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.50 s | UNSAT (276556 states) | - |
| c007 | root9: x1 OR x2, keep x1 x2 ; root9: x5 OR x8, keep x5 x8 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.22 s | UNSAT (114922 states) | - |
| c008 | root9: x1 OR x4, keep x1 x4 ; root9: x2 OR x4, keep x2 x4 ; root9: x4 OR x5, keep x4 x5 ; root9: x4 OR x8, keep x4 x8 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.32 s | UNSAT (192818 states) | - |
| c009 | root9: x1 OR x5, keep x1 x5 ; root9: x2 OR x8, keep x2 x8 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.33 s | UNSAT (194967 states) | - |
| c010 | root9: x1 AND x6, keep x1 x6 ; root9: x2 AND x7, keep x2 x7 ; root9: x5 AND x7, keep x5 x7 ; root9: x6 AND x8, keep x6 x8 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.66 s | UNSAT (385849 states) | - |
| c011 | root9: x1 OR x6, keep x1 x6 ; root9: x2 OR x7, keep x2 x7 ; root9: x5 OR x7, keep x5 x7 ; root9: x6 OR x8, keep x6 x8 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.17 s | UNSAT (88449 states) | - |
| c012 | root9: x1 OR x7, keep x1 x7 ; root9: x2 OR x6, keep x2 x6 ; root9: x5 OR x6, keep x5 x6 ; root9: x7 OR x8, keep x7 x8 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.35 s | UNSAT (194095 states) | - |
| c013 | root9: x1 OR x8, keep x1 x8 ; root9: x2 OR x5, keep x2 x5 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.45 s | UNSAT (261845 states) | - |
| c014 | root9: x4 OR x6, keep x4 x6 ; root9: x4 OR x7, keep x4 x7 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.20 s | UNSAT (102856 states) | - |
| c015 | root9: x6 OR x7, keep x6 x7 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.20 s | UNSAT (103443 states) | - |
| c016 | root10: x0 AND x1, keep x0 x1 ; root10: x0 AND x5, keep x0 x5 ; root10: x2 AND x3, keep x2 x3 ; root10: x3 AND x8, keep x3 x8 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.46 s | UNSAT (262530 states) | - |
| c017 | root10: x0 OR x1, keep x0 x1 ; root10: x0 OR x5, keep x0 x5 ; root10: x2 OR x3, keep x2 x3 ; root10: x3 OR x8, keep x3 x8 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.16 s | UNSAT (85646 states) | - |
| c018 | root10: x0 OR x2, keep x2 ; root10: x0 OR x8, keep x8 ; root10: x1 OR x3, keep x1  ; root10: x3 OR x5, keep x5 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.30 s | UNSAT (168569 states) | - |
| c019 | root10: x0 OR x2, keep x0 x2 ; root10: x0 OR x8, keep x0 x8 ; root10: x1 OR x3, keep x1 x3 ; root10: x3 OR x5, keep x3 x5 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.33 s | UNSAT (183268 states) | - |
| c020 | root10: x0 AND x4, keep x0 x4 ; root10: x3 AND x4, keep x3 x4 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.46 s | UNSAT (256208 states) | - |
| c021 | root10: x0 OR x4, keep x4 ; root10: x3 OR x4, keep x4 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.23 s | UNSAT (126360 states) | - |
| c022 | root10: x0 OR x4, keep x0 x4 ; root10: x3 OR x4, keep x3 x4 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.22 s | UNSAT (119948 states) | - |
| c023 | root10: x0 OR x6, keep x0 x6 ; root10: x0 OR x7, keep x0 x7 ; root10: x3 OR x6, keep x3 x6 ; root10: x3 OR x7, keep x3 x7 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.25 s | UNSAT (149909 states) | - |
| c024 | root10: x1 AND x2, keep x1 x2 ; root10: x5 AND x8, keep x5 x8 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.37 s | UNSAT (224581 states) | - |
| c025 | root10: x1 OR x2, keep x1 x2 ; root10: x5 OR x8, keep x5 x8 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.21 s | UNSAT (109610 states) | - |
| c026 | root10: x1 OR x4, keep x1 x4 ; root10: x2 OR x4, keep x2 x4 ; root10: x4 OR x5, keep x4 x5 ; root10: x4 OR x8, keep x4 x8 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.33 s | UNSAT (191526 states) | - |
| c027 | root10: x1 OR x5, keep x1 x5 ; root10: x2 OR x8, keep x2 x8 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.36 s | UNSAT (215518 states) | - |
| c028 | root10: x1 AND x6, keep x1 x6 ; root10: x2 AND x7, keep x2 x7 ; root10: x5 AND x7, keep x5 x7 ; root10: x6 AND x8, keep x6 x8 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.52 s | UNSAT (301587 states) | - |
| c029 | root10: x1 OR x6, keep x1 x6 ; root10: x2 OR x7, keep x2 x7 ; root10: x5 OR x7, keep x5 x7 ; root10: x6 OR x8, keep x6 x8 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.14 s | UNSAT (79686 states) | - |
| c030 | root10: x1 OR x7, keep x1 x7 ; root10: x2 OR x6, keep x2 x6 ; root10: x5 OR x6, keep x5 x6 ; root10: x7 OR x8, keep x7 x8 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.26 s | UNSAT (147732 states) | - |
| c031 | root10: x1 OR x8, keep x1 x8 ; root10: x2 OR x5, keep x2 x5 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.38 s | UNSAT (228911 states) | - |
| c032 | root10: x1 AND w9, keep x1  ; root10: x2 AND w9, keep x2  ; root10: x5 AND w9, keep x5  ; root10: x8 AND w9, keep x8  | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.21 s | UNSAT (118243 states) | - |
| c033 | root10: x1 AND w9, keep x1 w9 ; root10: x2 AND w9, keep x2 w9 ; root10: x5 AND w9, keep x5 w9 ; root10: x8 AND w9, keep x8 w9 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.16 s | UNSAT (87873 states) | - |
| c034 | root10: x1 OR w9, keep x1  ; root10: x2 OR w9, keep x2  ; root10: x5 OR w9, keep x5  ; root10: x8 OR w9, keep x8  | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.24 s | UNSAT (138123 states) | - |
| c035 | root10: x1 OR w9, keep x1 w9 ; root10: x2 OR w9, keep x2 w9 ; root10: x5 OR w9, keep x5 w9 ; root10: x8 OR w9, keep x8 w9 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.15 s | UNSAT (83311 states) | - |
| c036 | root10: x4 OR x6, keep x4 x6 ; root10: x4 OR x7, keep x4 x7 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.19 s | UNSAT (105999 states) | - |
| c037 | root10: x4 AND w9, keep  | dp (search/dpC.cpp, 13 steps, no symmetry) | 1.48 s | UNSAT (975046 states) | - |
| c038 | root10: x4 AND w9, keep w9 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.57 s | UNSAT (329910 states) | - |
| c039 | root10: x4 AND w9, keep x4  | dp (search/dpC.cpp, 13 steps, no symmetry) | 1.21 s | UNSAT (722713 states) | - |
| c040 | root10: x4 AND w9, keep x4 w9 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.59 s | UNSAT (338616 states) | - |
| c041 | root10: x6 OR x7, keep x6 x7 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.16 s | UNSAT (84335 states) | - |
| c042 | root10: x6 OR w9, keep x6  ; root10: x7 OR w9, keep x7  | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.26 s | UNSAT (144169 states) | - |
| c043 | root10: x6 OR w9, keep x6 w9 ; root10: x7 OR w9, keep x7 w9 | dp (search/dpC.cpp, 13 steps, no symmetry) | 0.15 s | UNSAT (84841 states) | - |
| sat-n9/n14 final | literal CNF n=9 and n=14 | kissat 4.0.4 | killed after ~11 min each (coordinator: no longer useful) | UNDECIDED by SAT | sat/s9.out, sat/s14.out |

## 2026-11-24 15:52:37 coordination (parent)
Full-power phase started. Team: search agent (pruning rules + certificate export), kernel benchmark (kbench/REPORT.md), split/reduce-door research (SPLIT.md), Lean checker + soundness (checker/). Sonnet agents will be added for mechanical certificate generation/compilation once the format is fixed. Memory: solver caps sum ≤ 16 GB; at most one Lean process per agent, RSS ≤ 4 GB.

## 2026-11-24 16:20:47 parent: kernel budget established
kbench: ~2.1 ms/expansion (Nat template), ~140k expansions per file (5 min single-pass), chunk theorems <= ~5000 expansions each for memory; listed tables capped ~6000 states by 512 KiB -> kernel-run fuel DFS without memo. Target: <= ~80k DFS nodes with Lean-provable pruning. Split via reduce door only as fallback (SPLIT.md).

## 2026-11-24 16:21:51 parent
checker/Core.lean: generic sound checker (table-based), end-to-end for n<=10 (186 states) and n<=11 (2012 states); ~16 ms/state, ~4000 states/file. Next: fuel DFS with prune hooks (checker agent), rectangle-rule soundness (new agent, rect/), stronger pruning (search agent).

## 2026-11-24 16:44:15 parent
Class rule (NOTES-search.md 3.4/4): n=14 -> 8,641 expansions, 1,322 memo states (cert/table_nosym.txt). rect/Rect.lean: Reach.kw + rectP1 sound (K=0 case). In progress: general-K soundness (rect agent), table checker + rule wiring (checker agent), kernel-cheap refutation (search agent), prior art / other PRs (RESEARCH.md).

## Class rule results (session 2, see NOTES-search.md)
| id | constraint | solver | runtime | result | log |
|----|-----------|--------|---------|--------|-----|
| class-dfs | whole statement, 14 steps, DFS without memo/symmetry/order, rules: size, cover, side condition, class rule (every K) | cert/dfsK.cpp, cert/spec.py (independent Python) | 0.5 s / 30 s | UNSAT; 8,729 expansions (side 'dom' or 'neq'), 9,861 with no side condition | cert/dfs_dom.txt, dfs_neq.txt, dfs_none.txt |
| class-cnt | same in the convention of checker/gen_dfs.py (m = true) at n = 12 / 13 / 14 | cert/cnt.cpp | seconds | UNSAT; visited / expanded = 2 / 0, 2,345 / 51, 234,485 / 8,641 | cert/cnt_table.log, cnt_hist.log |
| class-tab | ORIGINAL statement (m = false), layered memo table, lookup first | cert/tab.cpp + cert/tabcheck_eq.py (independent Python closure check) | 1 s / 13 s | UNSAT; 1,308 states (423 with 4 symmetries); 86,276 child refutations (K=0: 52,824, K=1: 23,470, K=2: 8,950, K=3: 944, K=4: 88) | cert/table_eq_nosym.txt, table_eq_sym.txt |
| class-15 | sanity: 15 steps from the 10 base words, all rules on | cert/genK.cpp | 1 s | FOUND (15 final states) | - |
| fuzzC | 280,000 random correct shared-gate circuits for 4095, every state along them must pass the class rule (exact kappa <= 6) | cert/gencirc.py + cert/fuzzC.cpp | 2 min | 0 violations in 4.2M states; a wrong rule (one label too few) is rejected 40,778 times in 40,000 circuits | cert/fuzzC_*.log |
| fuzzK | 16M random AND/OR DAGs (base words, random words, tiny grids) | cert/fuzzK.cpp | 5 min | 0 violations (weak test: the variants MUT1/MUT2/MUT5 of the rule are not detected by it either) | - |
