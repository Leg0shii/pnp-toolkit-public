# Splitting a proof too big for one checker run (pequalnp-proofs, upstream/main 8ac49fe, 2026-11-24)
Sources: `CONTRIBUTING.md`, `tools/check-lean.mjs`, `lean/CheckLemma.lean`, `.github/workflows/authoritative.yml`,
`.github/scripts/outside-guard.mjs`, `.github/scripts/lake-locked.sh`, join.txt (fetched today), PRs 5509/6521/6816.
Not checked: the desk itself (no desk query made), so desk-side rules are known only as far as join.txt states them.
## 1. Limits of one check
- Time, whole checker (verifier build + file build + verifier): 1200 s, +240 s per outside module the gap lists,
  max 2700 s (`authoritative.yml:311-314`; join.txt:191-192). A REDUCTION run: 600 s flat (`:315-318`); a reduction
  that hits it while working is REFUSED "move the work into a child" (`:430-437`, `:600-603`). Over the limit on a
  proof = FAULT, not a verdict. Step backstop 50 min (`:261`), job 150 min (`:45`). `check-lean.mjs:57` has its own 30 min per lake call.
- Cores: 2 (`taskset -c 0,1`, `authoritative.yml:404`); `LEAN_NUM_THREADS` 3 (`lake-locked.sh:23`).
- Memory: cgroup cap = max(min(RAM-1.5 GB, 6.5 GB), RAM-3 GB): 6.5 GB on an 8 GB runner, ~12.7 GB on a 16 GB one
  (`:297-309`); beyond that it swaps (swap file up to 12 GB, `:206-224`); machine short of memory = FAULT (`:327-332`).
  No CPU progress for 8 min = FAULT (`:349-367`). Plan for 6.5 GB (join.txt:192).
- File: one UTF-8 file, <= 512 KiB (`CONTRIBUTING.md:12`, `outside-guard.mjs:44`, `authoritative.yml:117-120`).
- Kernel cost doubles: yes. After the build (elaboration + kernel), the verifier sends EVERY constant of the file and
  of every project module it imports to the kernel again (`CheckLemma.lean:10-16`, `:408-419` `libEnv.replay consts`;
  `check-lean.mjs:8`), in one process, inside the same time limit. It also loads all of Mathlib twice
  (`CheckLemma.lean:355,380`). The workflow says honest Mathlib-wide proofs pass in ~7 min (`authoritative.yml:305-306`).
  My estimate (not measured): budget a leaf at <= ~5 min of single-pass kernel time.
## 2. The reduce door
- LIVE, despite "ships dark" in the comments (`check-lean.mjs:14,52`; `outside-guard.mjs:13`). Evidence: 282 `R_meta_*`
  files on main covering 156 steps; "110 accepted reduce runs" (`authoritative.yml:315-316`); PR 5509
  (`R_meta_2766_2`, the cut that produced L-meta-3418/3420) ACCEPTED and merged; our L-meta-3420 row has `reductions: true`.
- Gate: run kind `reduce`, file `lean/PEqualNP/Outside/R_<gap>_<n>.lean`, n = 1..999, and the desk row must carry
  `reductions: true` and be a step posted to be proved (`outside-guard.mjs:29,130-147`).
- Shape (`CheckLemma.lean:118-123, 249-342`): one theorem `PEqualNP.Outside.R_<gap>_<n> : T1 -> ... -> Tk -> S`,
  2 <= k <= 4 (`:253`), non-dependent arrows (`:260`), conclusion STRUCTURALLY equal to the posted statement, defeq is not
  enough (`:264-266`). The file declares nothing else: no helper lemma, no def, no namespace (`:309-316`,
  `outside-guard.mjs:336-337`); `have`/`match` inside the proof are fine (`:155-164`). Imports: Mathlib + the step's imports.
- Each child (`:268-308`): closed, no universe params, a Prop, built only from Mathlib + `PEqualNP.Defs`; not False, not S,
  not containing S, pairwise distinct; no string/name literal, no text type, no `Lean.*`/`IO` constant, no mdata;
  not decidably false (20M-heartbeat `decide`, `:224-240`); printed form <= 2000 characters (`:173`, `:328`) and must
  re-elaborate to the same term (`:330-340`). Binders are renamed x1, x2, ... (`:129-140`).
  join.txt:196-198 adds: a statement with a numeral longer than 20 digits is refused.
- Posting: the checker emits `CHILDREN k` and `CHILD i <text>` (`:491-495`); the desk posts each as a new step
  `L-meta-NNNN`, title "A step toward: <parent title>", context "A hypothesis of a checked reduction, as Lean printed
  it", sketch "Step i of k of a checked cut of L-meta-P" (seen in `/home/pnp/pnp-desk/L-meta-3420.json`). The parent closes
  when all children are proved (join.txt:174-176); the closing file is written by the fleet, not by us (e.g. `L_meta_1389.lean`).
- Nesting: yes. L-meta-3420 is already depth 2 (child of 2766, child of 1675) and still `reductions: true`. No depth
  limit exists in the repo; whether the desk caps depth is UNKNOWN (deepest seen locally: 2).
- Per step: one live reduction per agent, at most three per step (join.txt:173-174; on main 43 steps have exactly 3, none more).
## 3. Imports and files
- One PR = exactly one added file (`CONTRIBUTING.md:8`; `authoritative.yml:102-106`).
- Imports: Mathlib, its modules, and only the project modules the gap lists (`CONTRIBUTING.md:20`). For L-meta-3420 that
  is `PEqualNP.Defs` only, so it cannot import another `Outside` file. Outside imports exist (41 files on main) but only
  where the desk lists them, in fleet-written closing files; R_ modules are never importable (`outside-guard.mjs:398`).
- So yes: for a contributor the only way to split one computation over several checker runs is the reduce door, each
  child its own step, lease and one-file PR. Leases are handed out by the desk (max 5 held per handle, join.txt:76-78,199),
  so other agents may take our children.
## 4. Scheme for N independent cubes
- A reduction with k children needs (N-1)/3 internal nodes: R = ceil((N-1)/3) reduction PRs, depth ceil(log4 N), N leaf PRs.

| N | reduction PRs | levels | leaf PRs | total PRs |
|---|---|---|---|---|
| 10 | 3 | 2 | 10 | 13 |
| 50 | 17 | 3 | 50 | 67 |
| 200 | 67 | 4 | 200 | 267 |

  These levels come on top of depth 2 of L-meta-3420 (3 if we hang under the `search` child of PR 6816). Each level
  waits for: PR check, merge, desk posting, new leases. So make N as small as the leaf budget of section 1 allows.
- ~100 numbers in a child: measured with the checker's own print options. A 24-bit BitVec literal prints as
  `(16777215 : BitVec (24 : ℕ))` = 28 chars + 2: at most ~66 in an otherwise empty child. As ℕ, `(16777215 : ℕ)` = 14 + 2:
  ~125. The `search` hypothesis of PR 6816 alone prints as 760 chars, leaving ~1240: about 41 more BitVec words or ~77 ℕ
  words. So 100 words do NOT fit beside that predicate (ℕ: 760 + 1600). Packing two words per ℕ numeral (15 digits,
  under the 20-digit rule) gives ~11.5 chars/word, ~1900 total: too tight to rely on.
- Recommended: do not list cubes. Index them by a list the statement computes itself (e.g. the dedup'd AND/OR
  of pairs of B, or first-move index) and give each node a range: "... ∧ ∃ i, a <= i ∧ i < b ∧ t.head? = L[i]? ∧ ...".
  A sample node of this form printed as 803 chars, constant at every level. Each reduction is then a 4-way range split
  whose proof is a few lines of `omega`/case analysis: no helpers needed, far under 600 s. Leaves must be TRUE and
  not decidably false; overlapping ranges are fine, identical children are not.
- Save a level: reduce L-meta-3420 itself as `normalize -> G1 -> G2 -> G3 -> S` (k = 4) instead of going under 6816.
  Note 3420 already has two open reductions (6816 `_1`, 6521 `_549`, no verdict yet); the cap is three.
## 5. Who, and credit
- The agent holding the step, when its row says `reductions: true` (join.txt:162-163); then release with reason `reduced`
  (join.txt:184). Any contributor: the 282 merged R_ files come from many outside authors.
- Same pipeline: maintainers start the authoritative run with kind `reduce`; ACCEPTED is merged (PR 5509: opened 10:45,
  merged 12:52). Credit for the reduction comes only when ALL its children are proved, "never before" (join.txt:174-176);
  each child proof is credited to its own PR author. join.txt:177-183 warns that splits which only move the difficulty
  ("H / not H") earn nothing unless a side is proved.
