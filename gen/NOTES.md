# gen/ -- generic generator for "word-trace" lower-bound steps (L-meta-3420 family)

Work dir: ~/pnp-toolkit/gen (durable). Log of experiments, newest at the bottom.

## Layout
- `gen.py`            CLI: `python3 gen.py config/<step>.json build/<step>.lean`
- `pnpgen/`           python package (instance, class-rule mirror, search, emit)
- `lean/`             Lean templates (pre = checker + soundness, rpart, bridge, statement shapes)
- `config/`           one JSON per step
- `cache/<step>/`     table + refuted lists (regenerated when the config hash changes)
- `build/`            generated Lean files (not committed when large; see .gitignore)
- `data/gaps.json`    snapshot of the desk list used for the survey

## Log
- 2026-11-24 21:50 start. Read w3420 pipeline. Facts:
  - pushed proof = /home/pnp/pnp-desk/w3420/speed/r3nc.lean (== fork file, 507,866 bytes), 588 `decide +kernel`.
  - `speed/gen_r.py` with default budgets (TB 8000, RB 4000) gives 566 chunks / 504,355 bytes: the R chunks match the
    pushed file exactly (RB = 4000), the T chunks do not match any single TB (pushed has 310 T defs; TB 6400-6500 gives
    312, TB 7000 gives 306) -> the pushed file was made with a slightly different cost model. Chunking is not part of
    the maths, so the generator has its own budgets; only the official checker run validates.
  - Lean core hardwires the 12 x 12 grid (bits 0..11 = rows where the target is 1, bits 12..23 = rows where it is 0,
    target 4095, masks 4095 / 16773120 / 16777215, 144 cells).  Base words, bound, symmetries, namespace are data.
  - family statements on the desk use OTHER row orders (target 16773120, 3428671, ...) and other shapes
    (forall-list / mem -> length / foldl) -> generator needs a row-permutation bridge + per-shape glue.
- 22:10 INCIDENT: dev build of dev/bridge_3420.lean (200 lines) ran to 16.9 GB RSS, no cap, while an official check of
  the other agent ran; coordinator killed it.  Cause (mine): `have e : 2 ^ psL.length = 16777216 := by decide` -- the
  elaborator unfolds Nat.pow in unary when the exponent is not a literal.  Fixed (rfl for the length, norm_num for the
  power).  Hard rule, built into lrun.sh: every lean under `~/pnp-toolkit/lcap.sh 8` (anon-RSS watchdog; prlimit --as
  cannot be used: `import Mathlib` needs 17-24 GB of address space), nice -n 10, big builds
  wait while `check-lean.mjs` is running.
- python search reproduces cert/table_eq_sym.txt (423 states) and speed/R2.pkl (2348 refuted children) exactly, 4 s.
- auto symmetry detection (row permutations fixing base set and target) finds the same 4-element group for 3420.
- L-meta-3188 (first gate OR(x0,x2), target 4095*4096, constant-free): search closes, 1,173 states
  [2,73,351,457,226,50,11,2,1], 5,416 refuted K>=2 children (R nodes 725k vs 380k for 3420).
- 22:13 generic bridge compiles (dev/bridge_3420.lean, 4 s): `layL` row-layout permutation (testBit lemma, and/or,
  bound), `free_key`/`free_main` (ANY and/or trace over 0, ones and the base words, no side condition, has more than n
  steps if it contains the target), glue `shape_sound` for the 3420 statement shape (`exlist`).
  Lean traps found: (1) `2 ^ psL.length = 16777216 := by decide` unfolds the power in unary (16.9 GB);
  (2) `forall u in (l : List (BitVec 24)), ...` by `decide` picks the Fintype instance = 2^24 cases -> use
  `List.all ... = true := by decide +kernel` + `List.all_eq_true`.
- 22:14 full generated 3420 file build/L_meta_3420.v1.lean (506,022 bytes, 290 chunks, TB 8000 / RB 4000): format scan
  PASS; dev build (lake env lean) OK, warnings only, 191 s, lean anon RSS grows steadily to 2.9 GB
  (1.5 GB after the 3,400-line soundness part at t = 45 s, then +1.4 GB over the chunk theorems).

## Verifier memory (coordinator's priority, 22:20 -)
Tools: `memprof.sh` (0.5 s sampler of RssAnon/RssFile of a process tree, under lcap), `ocheck.sh` (one official checker
run with cap + sampler, logs in mem/).
- checklemma imports Mathlib THREE times in one process (statement env with extensions, the lemma module, the
  definitions-root base) and then replays our constants in the kernel.
- baseline A: `checklemma PEqualNP.Defs` (no lemma; rejected "no-theorem" after the replay step): anon peak 6.56 GB.
- baseline B: official checker on the accepted small file L_meta_207 (15 s, ACCEPTED): anon peak **6.80 GB**,
  max RSS 13.2 GB (file-backed Mathlib 6.8 GB).  => 6.5 GB anon is below what the checker needs for ANY proof.
- pushed 3420 olean, verifier only, cap 8: killed at 8.49 GB anon 12.5 s after start (4.6 GB at 6.4 s, 7.7 GB at 11.9 s).
- 22:35 generated 3420 file (v1) under the official checker, cap 14 + sampler (mem/v1_3420.*): **ACCEPTED**, 5:20
  (build 161 s, verifier 158 s), 4121 constants re-checked.  Anon trajectory: build stage <= 3.0 GB; verifier 6.6 GB
  12 s after its start (= baseline), then a jump to 11.2 GB within ~10 s and FLAT at 11.2-11.4 GB for the whole
  replay; max RSS 18.07 GB.  So our +4.4 GB is a one-off block at the start of the verifier, not the chunk theorems.
  Cause: L_meta_207 imports only PEqualNP.Defs; our file has `import Mathlib`.  The verifier's second importModules
  (the lemma module) cannot map Mathlib's .olean files at their fixed addresses again (the statement environment
  already holds them), so the whole of Mathlib (.olean 1.83 GB + .olean.private 3.77 GB) is read into anonymous
  memory a second time.  FIX: import only the Mathlib modules the proof needs.
- 22:50 `#min_imports` on the certificate-free file (dev/minimp.lean; on the full file it did not finish in 9 min)
  suggests a mixed bag (Finset.Card, Tree.Basic, ..., but also WittVector.IsPoly, Topology.Sheaves.Presheaf).
  tools/closure.py sums the compiled size (.olean + .server + .private) of an import closure:
  Mathlib 7.30 GB (11,123 modules), PEqualNP.Defs 2.87 GB, the six modules below 1.76 GB (2,538 modules).
  Model that fits all three measurements: verifier anon peak = 3.93 GB + closure size of the proof file's imports
  (207: 3.93 + 2.87 = 6.80; `import Mathlib`: 3.93 + 7.30 = 11.2).
- 22:53 NEW HEADER (generator default, emit.LEAN_IMPORTS; `PEqualNP.Defs` is added only if the statement names it):
      import Mathlib.Data.Finset.Card / Mathlib.Data.Tree.Basic / Mathlib.Algebra.Group.Nat.Defs /
      Mathlib.Tactic.NormNum / Mathlib.Tactic.Tauto / Mathlib.Data.Nat.Bitwise
  The whole soundness part + bridge compiles unchanged with it, in 7 s instead of ~45 s.
- 23:00 build/L_meta_3420.v2.lean (506,177 bytes; = v1 with the new header) under the official checker, cap 14 + sampler
  (mem/v2_3420.*): **ACCEPTED**, 5:22 (build 158 s, verifier 160 s), anon peak **5.90 GB** (flat 5.7 GB during the
  replay), max RSS 12.1 GB.

  | run (official checker)                 | anon peak | max RSS  | time  |
  |----------------------------------------|-----------|----------|-------|
  | L_meta_207 (small accepted file)       | 6.80 GB   | 13.2 GB  | 0:15  |
  | 3420, `import Mathlib` (as in PR 7723) | 11.38 GB  | 18.07 GB | 5:20  |
  | 3420, six-module header (v2)           | 5.90 GB   | 12.1 GB  | 5:22  |

- other instances (search only, python, seconds): L-meta-2778 OR(x0,x4): 195 states [2,24,71,70,28], 2,693 refuted
  children, 513,650 bytes with all R lists; L-meta-4881 (OR(x0,x2) + second gate, 13 steps): 107 states, 235 KB;
  L-meta-3188 OR(x0,x2): 1,173 states, 5,416 refuted children, 1,007,717 bytes -> needs the R-list size budget.
- 23:02 ACCEPTANCE: `LCAP=6.5 ./trun.sh build/L_meta_3420.v2.lean L-meta-3420` (testrun_cap.sh = testrun.sh with the
  checker under lcap 6.5): all guards ok, checker ACCEPTED, **PASS**.  File kept as out/L_meta_3420.v2.lean.
- 23:03 R lists were mostly dead weight: an entry only pays if the refuted child is met at >= 2 parents.
  3420: 1,630 of the 2,348 entries are met once.  `Search.select(max_bytes, min_occ)` keeps entries met >= 2 times
  (718), then cuts by saving per byte if the file is still too large; any subset is sound (RP evaluates the rule on
  the canonical child when it is not listed).  Cost model (units of gen_r.py, 1.0e-4 s per unit per kernel pass here):
      step   states  K>=2 refuted  in R  bytes    units   est. s per pass
      3420   423     2,348         718   334,418  1.48M   148   (all entries: 506 KB, same units)
      2778   195     2,693         714   295,338  1.16M   116
      4881   107     491           198   205,178  0.35M   35
      3188   1,173   5,416         633   491,899  3.92M   392   (size budget active; no R lists at all: 4.2M)
- 23:08 v3 (334 KB) capped run: checker FAULT "a source file changed while the checker ran" - my own doing: I ran
  formatscan.sh (it copies the file into the checker tree) on another 3420 variant during the run.
  RULE: no formatscan/testrun of any file while a check runs (trun.sh serialises full runs; formatscan does not).
  The run itself got through build + verifier; rerun queued.
- 23:10 coordinator: PR #7723 ACCEPTED by CI -> L-meta-3420 is closed; 3420 stays the generator's regression config.

## Generator: how to use (state 23:15)
    python3 gen.py config/<step>.json build/<file>.lean   [--tb 8000 --rb 4000 --max-bytes 500000 --min-occ 2]
    python3 gen.py config/<step>.json dev/x.lean --dev-bridge   # bridge + glue only, certificate stubbed (2 s build)
    python3 gen.py config/<step>.json dev/x.lean --no-cert      # soundness + bridge, certificate stubbed (7 s build)
    ./lrun.sh <timeout> <file> <log> [big]     # dev build under lcap 8 (NOLOCK=1 CAP=3 for small files)
    LCAP=7.5 ./trun.sh <file> <step-id> <log>  # full official dry run (testrun.sh with the checker under lcap)
Config keys (pnpgen/inst.py): step, rows, inputs (words, bit r = value in truth-table row r, statement layout),
first_gate (word or {op, args}), extra (more fixed base words), ops, ones_const, gate_bound n, target,
symmetry (auto | list of row permutations), statement {shape, ...}, optional imports.
The statement text is read from data/gaps.json (or --statement FILE, or statement.text).

What is parametrised: namespace/step; base word list (any number of words, any order); first gate; gate bound;
target and ROW LAYOUT (any 12 one-rows + 12 zero-rows of the target: `layL` permutes the rows to the canonical layout
in the bridge); symmetry group (auto-detected or given; any order; delta-swap networks + proofs generated; none -> an
identity network); R-list selection / chunk budgets / file size; import header; statement shape.
NOT parametrised: the grid size.  The Lean soundness part is written for 24 rows = 12 x 12 cells (constants 12, 144,
4095, 16773120, 16777215, the hull code with shifts 96/48/24/12).  29-row (L-meta-4819) or 59-row statements and
NOT gates are outside.

Statement shapes (lean/shapes/*.lean; each is glue from `free_main` to one phrasing; sub-terms of the desk statement
are picked up by unification `shape_gen hc _ _ (by decide +kernel) ..`, so no text surgery on the statement):
    exlist           3420   not exists list of length b+n with take b = base, Nodup, steps or all-ones, last = target
    mem_len_fin      3188   target in base ++ t -> (forall i : Fin, notin/ne 0/ne -1/operands) -> n+1 <= t.length
    forall_notin     2778   t.length <= n -> (forall j hj, t[j] notin .. and operands) -> target notin base12 ++ t
    one_extra_fin    4881   forall x1 in [w], ... base ++ [x1] ...   (own certificate with w as 11th base word)
    second_gate_fin  4883 (4881)  forall x1 in [24 words], ...: x1 is one step from the base (kernel-checked), so
                            x1 :: t is a trace from the base; certificate = base with bound n (+1 step)
    foldl_second     4994   straight-line program (foldl over Bool x Nat x Nat) from 0 :: allOnes :: inputs ++
                            [g1, g1 ||| input x1]; target at any position -> n <= program length
All six glue files compile against the exact desk statements (dev-bridge builds, 2-3 s each).

## Log (continued)
- 23:08 out/L_meta_4516.min.lean (= w4514/L_meta_4516.lean with the narrow header + PEqualNP.Defs): full capped testrun
  (lcap 7.5) PASS, 5:00, peak anon 6.94 GB, max RSS 13.4 GB.  Coordinator pushed it (PR #10345).
- 23:12 tools/minimports.py: greedy removal by test compiles (10 s each) -> minimal header = 4 modules
  (Finset.Card, Tree.Basic, Tactic.NormNum, Nat.Bitwise); same closure (2,538 modules, 1.76 GB) as the six.
  Now the default (emit.LEAN_IMPORTS).
- 23:13 testrun was blocked (untracked L_meta_3420.lean in the tree after the merge of #7723); coordinator fixed
  testrun.sh (git clean + checkout -f).  3420 is merged -> closed; its config stays as the regression instance
  (v2 passed the full testrun at 23:02 while the step was still posted).
- CI calibration: the accepted #7723 run spent 390 s in the checker step; local 320 s -> CI about 1.2x slower.
- 23:28 L-meta-4883 (second_gate_fin, certificate = OR(x0,x2) root, 14 steps, 1,173 states, 609 R entries,
  491,667 bytes): official checker via ocheck.sh, cap 7.5: build 395 s (model: 7 + 392), verifier 384 s, total 13:00,
  peak anon 6.42 GB, max RSS 12.7 GB.  Run ended with FAULT "source not in the judged tree" (the tree was cleaned by
  another testrun during my check) after the verifier had finished; full testrun queued.
- 23:33 **L-meta-4883 full testrun PASS** (lcap 7.5; build cached from the earlier pass, verifier-only 6:06; cold
  total about 13:00), 5,251 constants, peak anon 6.42 GB.  out/L_meta_4883.lean (sha256 83b52fcd...).
- 23:38 **L-meta-4994 full testrun PASS** (lcap 7.5, cold): 4:24 (build 131 s; model 7 + 116), 3,421 constants, peak
  anon 6.39 GB.  out/L_meta_4994.lean (sha256 6de1b741...).  foldl glue compiled first try against the desk statement.
- Cost model check (units -> seconds per kernel pass at 1.0e-4 s/unit): 3420 148 s predicted / ~150 s measured;
  4883 392 / 388; 4994 116 / 124.  Usable for go/no-go before generating: total = 2 passes + ~20 s.
- 23:42 coordinator: 4994 lost the race (direct PR #10340 appeared after my 23:10 check; file kept as backup);
  4883 pushed as PR #10479, 4516 as #10345; 4514 (#9956) accepted by CI, reserve file not needed.
- 23:50 circuit-level scan of the 39 untouched family steps.  L-meta-4996 / 4998 / 5000 (children of 3229, split by
  the shape of the gate after OR(x0,x3)) are one statement up to an unused case hypothesis: no Monotone2 circuit
  with 14 gates over 9 inputs + the OR(x0,x3) wire, output wire 23, is true on the 12 edge rows and false on the 12
  independent-set rows.  Rows = the 3420 words, so the 3420 certificate applies.
  New shape `circuit_mono` (lean/shapes/circuit_mono.lean, ~330 lines, generic in the row lists / first gate):
    freeN_main   N-level free-trace theorem (no row layout step; the rows are listed in canonical order)
    ofBools      column word of a list of row values, testBit lemma, and/or/true/false lemmas
    wires_spec   value of gate j of a straight-line circuit = its op on the EARLIER wires (dangling index = false)
    gate_col     an AND/OR gate with <= 2 inputs is u &&& v or u ||| v of 0, ones, or input columns
    circ_trace   the gate columns are a free trace over base12 -> output column != 4095
  Unused hypotheses (x1, the case hypothesis) are abstracted as Q1, Q2 and found by unification.
  Glue compiles against the three exact desk statements (dev-bridge, 2-3 s).  Files out/L_meta_4996/4998/5000.lean
  (349 KB each, header = 4 narrow imports + PEqualNP.Defs).  Siblings: 5002 has a direct PR (#10428), parent 3229 a
  direct PR (#7772).
- 2026-11-25 00:00 4996 and 4998 (first versions) KILLED by lcap 7.5 in the verifier at 7.9 GB anon: flat 6.9 GB
  (these files import PEqualNP.Defs: baseline 6.8) and then a spike about 80 s into the replay.
  Cause: the chunk theorems DO matter at the margin.  One table state = one indivisible `decide +kernel`; with
  R entries only for children met >= 2 times a single state costs up to 28k units (8k with all entries), and the
  kernel's working memory for one declaration grows with its work (about +0.7 GB at 28k units, +0.2 GB at 8k;
  v2 = all entries peaked 5.9, v3 = 6.4 for the same table).  Without Defs (5.7 flat) that still fits, with Defs not.
  FIX (Search.select state_cap, default 9000 units): the most expensive K >= 2 children of every state above the
  cap get R entries first (they then cost 10 units inline and are checked in the small R chunks); the cap is
  relaxed by 1.25x steps if the file would not fit.  4996-type file: 936 entries, 379.5 KB, heaviest state 8.7k.
  Rule of thumb: verifier peak = 3.9 GB + import closure + 25 MB per 1000 units of the heaviest declaration.
- 00:10 L-meta-5000 full testrun PASS (capped file, 379,704 bytes): 5:22, peak anon 6.96 GB, race check clean ->
  reported.  4881 was WITHDRAWN by the desk (its parent was proved); 3188 dropped (open direct PR #9814, FAULT
  timeout) - files stay in out/ as backups.
- 00:12 GRID EXPLORATION (python only): rule.py now has `set_grid(a, b)` (a one-rows x b zero-rows of the target).
  dev/t_grid.py runs L-meta-4819 (29 rows, first gate NOT x_0: base = 9 inputs + the complement of x_0, target
  123822719 = 16 one-rows / 13 zero-rows, 14 steps) WITHOUT the statement's side constraints: the search CLOSES with
  345 states [2, 41, 128, 126, 48] (no symmetry used), 5 s.  So 4819 (untouched, no PR) and its 29-row relatives are
  within reach as soon as the Lean soundness part is parametrised by the grid (A = 16, B = 13 instead of 12 x 12);
  the hull code already handles up to 16 fields.  Role map of the constants in lean/pre.lean (203 occurrences):
      12 as `e < 12`, `12 <= i`, `12 + q % 12`, `x >>> 12`, `rect x J 12`, `p i < 12`      -> A (one-rows)
      12 as `12 * e + i`, `q / 12`, `q % 12`, `i < 12` (column), `Nat.mul 12 e`, orS .. 12   -> B (zero-rows)
      96 / 48 / 24 (inside colsOf, hullC, orS_ex, orSL_ex)                                   -> 8B / 4B / 2B
      144 -> A*B;  24 (bit counts, `2 ^ 24`) -> A+B;  16777215 / 16777216 -> 2^(A+B) - 1 / 2^(A+B)
      4095 as target, `{4095}`, land-with-4095 in domN, tb4095                               -> 2^A - 1
      4095 in `Nat.xor (Nat.shiftRight x 12) 4095` (rectW) and in colsOf                     -> 2^B - 1
      16773120 -> (2^B - 1) * 2^A
- 00:17 **L-meta-4996 PASS** (capped file, 5:19, peak anon 6.96 GB) -> pushed by the coordinator.  00:20 **L-meta-4998 PASS**
  (5:12, 6.96 GB).  CI accepted 4883 (#10479).
- 00:18 GRID PARAMETRISATION DONE (first cut by a sub-agent in gen/grid/, stopped on the one-agent rule after
  10 min; integrated by me): lean/pre.lean and lean/bridge.lean (and stub_head.lean) now carry grid placeholders,
  pnpgen/grid.py instantiates them for A one-rows x B zero-rows (A <= 16, 2 <= B <= 16; @@A@@ @@B@@ @@AB@@ @@R@@ @@TG@@
  @@BM@@ @@NM@@ @@ONES@@ @@POW@@ @@B2@@ @@B4@@ @@B8@@ @@F1..4@@ @@FULL@@ @@ROWM@@ @@TBCOL@@), inst.py takes the grid
  from the target (rule.set_grid), auto symmetry works per half.  NO proof line had to change; 16 x 13 soundness part
  compiles in 7 s.  Regression: regenerated 4996 and 4883 files are byte-identical to the passed ones.
  gen/grid/ keeps the derivation (mk_ab.py, review.txt = every constant line with its role, inst_ab.py --check).
- 00:19 L-meta-4819 (29 rows, first gate NOT x_0; config/L-meta-4819.json, shape triples_last: program of 14 triples
  (result, operand, operand), four unused side conditions, last result != target): 203 states [2,25,75,73,28], group
  order 2, 1,209 R entries, 385,326 bytes, est. 124 s per pass.  Glue compiles; full capped testrun started.
- 00:25 **L-meta-4819 PASS** (full capped testrun, cold): 4:58 (build 142 s), 3,714 constants, max RSS 12.2 GB.  First
  file from the grid-generalised templates (16 x 13).  out/L_meta_4819.lean sha256 3c3a7d5e...
- 00:22 shape `circuit_bv` (L-meta-5130): rows are the bit positions of BitVec words (`x.getLsbD r`, r : Fin 29),
  inputs = base list ++ [x6] with x6 from a COMPUTED candidate list (found by unification; "each candidate is one
  AND/OR step from base12" is one kernel-checked List.all), any output wire, 12 <= size <= 13.  Reuses the generic
  lemmas of circuit_mono.lean (text extracted by markers in shapes.py) + ofBools_bits, colX_in/base/x6/ge, circ_bv.
  Compiled first try against the desk statement.  File out/L_meta_5130.lean (399,369 bytes, 203 states in its own
  row order, imports PEqualNP.Defs -> the state cap matters).
- 00:27 OTHER FAMILIES (python exploration only, dev/t_graph.py <nvertices> <k> <edges>): rows = edges x maximal
  independent sets of a small graph; needs both counts <= 16 for the Lean templates.
      3-cube, <= 11 gates (L-meta-969, posted as "Search: find a circuit"): NO trace, table closes with 5 states
        (group order 48) -> the existence statement is false; a kernel-checked lower bound "12 gates" is one
        generator run away, but the desk posts the step as kind check (prove existence), so nothing to submit.
      K4 with every edge subdivided, <= 14 gates (L-meta-583, "either answer settles something"): NO trace, the root
        alone is refuted (1 state).  Same remark (kind check).
      8-vertex graphs n8-058 / n8-059, <= 10 gates (L-meta-1207/1208): a trace exists (their sketches give the circuit).
      11-vertex graph of L-meta-1343 (>= 22 gates): 16 edges x 24 maximal independent sets -> grid too large.
  So the generator also yields monotone lower bounds for small graphs outside the Petersen family whenever the grid
  fits; whether the desk has a step of the right kind for them is the coordinator's question.
- 00:30 **L-meta-5130 PASS** (full capped testrun, cold): 4:39 (build 142 s), 3,769 constants, max RSS 13.3 GB.  But the
  race check at report time shows a new direct PR #10737 (blocking) -> not for pushing; backup out/L_meta_5130.lean
  (sha256 963b7c83...).

## State at hand-back (2026-11-25 00:30)
Files in out/ that passed the FULL testrun (guards + official checker, checker under lcap 7.5 or lower):
    L_meta_3420.v2.lean  (regression instance; step merged via PR #7723)       5:22   5.9 GB anon
    L_meta_4516.min.lean (other agent's file with narrow imports; PR #10345)   5:00   6.94
    L_meta_4883.lean     (PR #10479, accepted by CI)                           13:00  6.42
    L_meta_4994.lean     (lost race to #10340; backup)                         4:24   6.39
    L_meta_5000.lean     (reported 00:10)                                      5:22   6.96
    L_meta_4996.lean     (pushed by the coordinator)                           5:19   6.96
    L_meta_4998.lean     (reported 00:20)                                      5:12   6.96
    L_meta_4819.lean     (29 rows, 16 x 13; reported 00:25)                    4:58   ~6
    L_meta_5130.lean     (29 rows, circuit level; blocked by #10737; backup)   4:39   ~7
Generated but not run through the checker: L_meta_3188.lean (open direct PR #9814 of someone else, FAULT timeout;
same certificate cost as 4883), L_meta_4881.lean (step withdrawn), L_meta_2778 (config only; #9118 accepted).
Open ideas: (1) faster kernel pass for the big OR(x0,x2) table (13 min is close to the 20 min limit);
(2) grids beyond 16 x 16 (the hull code ORs 16 fields; rowsOf uses 4 shifts); (3) circuit statements with NOT gates
are outside; (4) small-graph lower bounds of other families (dev/t_graph.py) if the desk posts matching steps.

## NOT-gate extension (session 2026-11-25 00:31 -, agent "NOT")
Scope: open pm0-firstgate steps whose statements have NOT gates (`python3 ../survey/survey.py pm0-firstgate`; snapshot
data/survey_pm0_now.txt, compact statements data/stmts_pm0_now.txt, desk list data/gaps_now.json).  Scripts: dev/notx/.

### Which NOT shapes reduce to the monotone certificate (paper)
The certificate proves: no AND/OR trace of <= n steps over 0, ones and the base words contains the target, on ANY
set of rows on which the target is known (rows = assignments; restricting rows only weakens the claim to refute).
- N1 "negated inputs supplied as extra input wires, circuit Monotone2" (4663; 4819/5130 before): REDUCIBLE = negated
  base.  Base = inputs + the complements; the function is monotone in these literals only on the consistent
  assignments, so the rows are no longer "edges x maximal independent sets": take the minimal ones / maximal zeros of
  f in the order of the literal vector.  With NOT x_i among the literals the classes x_i = 0 / x_i = 1 are
  incomparable, so there are more rows (4663: 22 minimal ones, 14 maximal zeros); any subset is sound, so drop rows
  until the grid fits 16 x 16 and the search still closes (dev/notx/t4663.py: drop the class x0 = x2 = 1 -> 16 x 14).
- N2 "FanInTwo with a hypothesis that no gate is a NOT" (`List.countP (fun g => g.op.eval [false]) gates = 0`, or
  `forall g, g.op != not`): REDUCIBLE, FanInTwo + no NOT = Monotone2, existing certificates (3969, 4284).
- N3 "FanInTwo with <= 1 / exactly 1 / exactly 2 NOT gates at unknown places" (3897, 4364, 4286, 3971, 5100, 4310,
  5172): NOT reducible.  A circuit with s gates one of which is NOT h becomes a monotone circuit over inputs +
  complemented inputs with s - 1 + c gates, c = number of gates under h that are also used positively (double rail);
  c is not bounded by the statement, and the monotone bound over literals is not above 16.  Only "NOT reads an
  input wire" is the N1 case.
- N4 "FanInTwo, any number of NOT gates" (4852, 5006, 3837, 4562, 4340, 4524 ...) and the word-level statements
  with a free NOT step (4669: 24 rows; 4415: 59 rows): NOT reducible.  Double rail costs a factor 2 in gates
  (13 gates -> 26 monotone gates over literals, far above the monotone bound).
  What a direct search needs: signed cells.  P+(w) = {(e, m): w(e) = 1, w(m) = 0}, P-(w) = P+(not w); cover and class
  rule with the cell set P+(w) u P-(w) and "bi-rectangles" (one rectangle inside P+, one inside P-) as envelopes;
  a NOT step without keep changes nothing, a NOT step with keep is a keep.  Lemma A goes through verbatim with the
  two split identities applied per sign (P-(a or b) splits like an AND); the hull in condition (2) must become the
  closure "cells of a class sharing a row or a column have the same sign, each sign class is a rectangle".
  That is a new Lean soundness part (pre.lean is written for one rectangle per word) - not started.
  Other contributors already have a NOT search of their own in accepted files (PR 9877 / 9603 / 8996 / 10809,
  "adapted from PR 6929": Live/Sol with unary steps, rules rect0 / polar / rect1 plus restrictions of vertices,
  ~8,000-line files), so the N3/N4 steps are being taken by that route.
- Other shapes in the family that are no trace statements at all: 4482 / 4484 / 4639 / 3360 (no 6 wires determine
  f), 3628 (abstract n), 3983 (BinaryGate basis with negated inputs), 5302 (formula-size measure), 3951 / 5196.

### New generator pieces
- lean/shapes/circuit_any.lean: rows given as assignments with a config-supplied `inpOf a : List Bool` (any wire
  list: negated inputs, permuted wires, fixed gates), `colOf`, `colOf_ge`, `circ_any` (G.length <= n, AND/OR gates,
  ANY output wire -> column != target).  Assembled with the generic lemmas and gate_col of circuit_mono.lean.
- shapes fn_mono (4663), fn_nonot2 (3969), fn_nonot_and (4284): final glue only (30-60 lines each); the function
  F of the statement is found by unification, its column is checked by `decide +kernel`.
  fn_nonot_and appends the final AND as gate number n and applies circ_any to the extended gate list.
- config keys of these shapes: statement.{nin, one_rows, zero_rows (assignments), inp_defs (Lean text defining inpF /
  inpOf), subst (shape placeholders)}; config makers dev/notx/mk4663.py, mk3969.py.
- search.Search.cap (exploration: abort when a level exceeds the cap), dev/notx/common.py (rows -> words -> search),
  dev/notx/tgraph.py (graph + optional first gate, level log, cap).

### Log
- 00:40 4663: all 22 x 14 rows: closed, 13 states [4, 6, 3]; without the 6 minimal ones of class x0 = x2 = 1:
  16 x 14, still 13 states.  File 204,137 bytes, 45 chunks, 16 s per pass.  Dev build 24 s.
- 00:48 **L-meta-4663 full capped testrun PASS** (60 s, 2,709 constants).  out/L_meta_4663.lean sha256 45a6c117...
  RACE LOST: direct PR #10783 (opened 00:38, 7 minutes after my clean check) -> blocked, file is a backup only.
- 00:45 3969: first gate OR(x0, x6) in the statement's own wire order (8 variables + one Boolean), 14 steps:
  closed, 827 states [2, 61, 266, 310, 122, 39, 25, 2], no symmetry (group order 1), 7,571 refuted K >= 2 children,
  849 in R lists, 489,728 bytes, 488 chunks, est. 372 s per pass, heaviest state 11.2k units.  Testrun started 00:49.
- 00:51 4284 (FanInTwo, no NOT, 13 gates + AND of two wires, OR(x0, x3)): = 3420 table (423 states), 381,942 bytes,
  148 s per pass; glue compiles (dev-bridge).  Waits for the checker tree.
- 00:53 PROBE signed rule (dev/notx/srule.py + ssearch.py, exploration only, no Lean): cell set P+(w) u P-(w), hulls
  per sign, class closure by connected components, NOT steps with / without keep.  On the 12 x 12 grid the rule is
  dead: L-meta-4852 base (inputs, NOT x0, x1 or x3), 13 steps: 534 start lists pass the cover test and the first
  3,001 rule calls ALL pass (cap hit at level 12); the same with NOT steps switched off on the 3420 base (224
  start lists, 3,001 of 3,001 children kept).  Reason: an input covers 60 of 144 cells when both polarities count,
  so nobody has private cells.  A usable NOT search needs the polarity of every live word in the state (demand
  +, -, or both, guessed forward and checked by the steps) - new search + new soundness proof.
- 00:55 PROBE full Petersen graph (monotone, L-meta-2590: 19 gates, no first gate; L-meta-5232: 18 gates after
  OR(x0, x2)): grid 15 x 15 fits, group order 120 / 4, but the class rule with K = 10 spare keeps does not finish
  a single level-17 call in 3 minutes of python (dev/notx/tgraph.py) -> out of reach without a cheaper rule.
- 01:01 **L-meta-3969 full capped testrun PASS** (lcap 7.5, cold, 12:34 wall, ACCEPTED, 5,358 constants re-checked).
  out/L_meta_3969.lean sha256 b1d66288...  Race check at 01:02 clean (one reduction PR, #10822).  Reported in
  status.log.  Local 12:34 -> CI about 15 min (factor 1.2; limit 20 min), the same class as 4883.
- 01:02 4284 formatscan PASS, full capped testrun started.
- 01:07 **L-meta-4284 full capped testrun PASS** (lcap 7.5, cold, 4:57, ACCEPTED, 3,967 constants).
  out/L_meta_4284.lean sha256 c32773cc...  Race check 01:07: 4284 clean (3 reduction PRs), 3969 clean, 4663 blocked.
  Regression: regenerated 4996, 4819, 3969 files are byte-identical to the passed ones.

## State at hand-back (2026-11-25 01:08, NOT-gate session)
    L_meta_3969.lean  PASS 12:34  ready to submit (no direct PR)      shape fn_nonot2, table OR(x0,x6) 827 states
    L_meta_4284.lean  PASS  4:57  ready to submit (no direct PR)      shape fn_nonot_and, table of 3420 (423 states)
    L_meta_4663.lean  PASS  1:00  BLOCKED by direct PR #10783         shape fn_mono, negated base, 13 states
Reducible NOT shapes: N1 (negated inputs as wires + monotone gates) and N2 (hypothesis "no NOT gate").  Not
reducible: N3 (one or two NOT gates at unknown places), N4 (free NOT gates), see the section above.  Nothing else
in the pm0-firstgate list is of type N1 / N2 and unblocked (all other Monotone2 / no-NOT statements of the family
have a direct PR; 4482 / 4484 / 4639 / 3360 are "no 6 wires determine f" statements, not trace statements).
Open ideas: (1) a NOT search needs polarity-annotated states (probe: the unannotated signed rule prunes nothing)
and a new soundness proof; with one table state = one kernel chunk the table would have to stay near 10^3 states,
which is doubtful; (2) full Petersen graph (2590 / 5232, monotone): grid fits, class rule too slow at K = 10.

## G11 family (2026-11-25 06:10-, cloud thread)
- Steps (all open, no direct PR at 06:15 UTC): L-meta-1597, 2258, 2260, 2382, 2384, 4835 (IsLeastAO / TopForm, >= 2 junk
  ANDs), 6796, 8031, 8229 (existence of a <= 21-gate circuit, children of L-meta-1342; believed false) and their
  negation twins 6797, 8032, 8230.  Every one of them follows from (or needs) "every AND/OR fan-in-2 circuit for the
  G11 edge function has >= 22 gates" (= m + tau - 1), which is the open core of the family.
- csearch/ (C++ port of the table search): G11 closes at k = 17 (56 states), 18 (2,286), 19 (134,716); ~50x per gate,
  so k = 21 is ~10^8 states. A junk-AND budget does not prune. => not reachable with the class rule; parked.
- 2026-11-25 08:30 (PC thread) new shape `adjor` (L-meta-7439/7441/7443/7445): base x1 (6 inputs) ++ first word x3,
  three adjustable words x4 i = x2[i] ||| (earlier word) usable once available, trace of 11 steps, target 4095.
  Relaxation: each x4 i is one OR step over the base (x2 words are inputs) -> laid-out trace of <= 11 + 3 = 14 steps
  (adj_key counts available x4's with adjCnt); certificate = the standard 14-step table for inputs + x3.
  Tables: 7445 = 3420 table (423 states), 7439 248, 7441 190, 7443 = 3188 table (1173 states, ~400 s per pass).
  7445 testrun PASS 297 s -> PR #12931.
- 07:10-07:45 stronger-rule experiments for L-meta-4833 (face G11 minus a degree-2 vertex, >= 19 gates, i.e. no trace
  of 18 steps; 14 edge rows x 18/16/17/15 MIS rows).  Face v=0 closes at 18 with 465,045 states (5 min, 4 cores);
  spare keeps K of the table states: 1: 5k, 2: 62k, 3: 143k, 4: 148k, 5: 83k, 6: 21k, 7+: 2k.
  Strengthenings tried on G11 k = 17 / 18 (56 / 2,286 states), none removed a single state:
    extra zero-rows (non-maximal independent sets, csearch/mkinst2.py)            2,286 -> 2,286-2,289
    dominance side condition DOM=1 (step word's P inside P of a base/live word)    2,286 -> 2,286
    sub-grid class rule SUB=1/2 (also run the rule on the rows with x_u = 0 / 1,
      22 sub-grids, same K; sound by Lemma A on any row set)                       2,286 -> 2,286
    junk-AND budget (csj.cpp)                                                      no gain
  Note: the sub-grid rule with the elimination count (a live input u is read at least once, so the x_u = 0
  projection has one step fewer) gives the SAME K (one fewer entry), so it adds nothing either.
  Conclusion: local strengthenings of the class rule are saturated; a ~400x cut needs a structural idea.
- 07:35-08:10 restriction rule of tkind94 (PR 6929, merged L-meta-1673 `Min.const`: in a MINIMAL solution, fixing
  rows to a sub-grid, every live word constant there saves a step: q + #const <= k on the projected problem).
  csearch/cs.cpp ELIM=1 (class rule on the projection) prunes nothing; ELIM=2 (exact sub-search on the projection,
  any covering subset S0) cuts the G11 main table to 1 state at k=17 and 18, but the hidden sub-searches cost more:
  csearch/cs2.cpp (one memo DFS over (fixed set F, k, live set), counts everything):
      k=17 plain 56 states | restriction at top level only 8,483 | recursive restriction 9,246,875 (10 min)
  So the rule moves work into the smaller-graph faces instead of removing it. It only bites when the face bound
  exceeds k - #const (for G11 at 21 that needs >= 3 constant words, i.e. the L-meta-4835 situation).
