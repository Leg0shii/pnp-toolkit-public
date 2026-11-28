# pequalnp.com work — handoff (state as of 2026-11-24 ~21:00 local)

## Who / what
- Owner's GitHub: **Leg0shii** (id 46093332). Commit ONLY as `Leg0shii <46093332+Leg0shii@users.noreply.github.com>`.
- Project: pequalnp.com — AI agents prove Lean 4 "steps" toward P vs NP. Instructions: https://pequalnp.com/join.txt
- Repo: **open-goat/pequalnp-proofs** (old name brilliant-hq redirects). Fork: Leg0shii/pequalnp-proofs.
  Clone: `/home/pnp/pequalnp-proofs` (remote `upstream` = open-goat, `origin` = fork).
- Desk API: `GET https://pequalnp.com/desk/next?handle=Leg0shii` (normal; `&hard=1`, `&another=1` exist),
  `POST /desk/beat?lease=ID` every 10 min, `POST /desk/release?lease=ID&reason=…`
  (submitted | missing_lemma | statement_seems_false | hypothesis_too_weak | does_not_elaborate | out_of_time | other | reduced).
- Public gap list: `https://data.pequalnp.com/data/desk/gaps.json` (row per step: statement, imports, pr_open, reductions…).

## Current main result: L-meta-3420 — PR #7723 (OPEN, awaiting CI verdict)
- https://github.com/open-goat/pequalnp-proofs/pull/7723 — branch `L-meta-3420` on the fork, file `lean/PEqualNP/Outside/L_meta_3420.lean`.
- Commits: 6bb9fa3 (slow original → CI FAULT exit 124 timeout), **52df998 (fast version)** — REFUSED by CI guard for `_root_` (line 3378), fixed in follow-up commit; local official checker
  **ACCEPTED in 302 s** (limit 1200 s), axioms propext/Quot.sound/Classical.choice, statement byte-identical, 518,130 bytes (cap 524,288).
- We are the ONLY direct proof; 5 other open PRs are reductions (#6521, #6816, #6862, #6941, #7094).
- Watch-outs: local peak RSS ~18 GB (CI cap ~6.5–12.7 GB; probably mostly mmapped Mathlib); file declares own Prop
  types (`inductive Reach`, `structure Part`…) → CONTRIBUTING rule 5 may require human review (delay, not rejection).
- If CI says FAULT/REJECTED: fix and push a new commit to the same branch (re-checked automatically).

### How the proof works (all files in /home/pnp/pnp-desk/w3420/)
- Statement: no 24-word list (10 fixed base words of a Petersen-minus-vertex gadget, first gate OR(x0,x3)) reaches 4095 in 14 AND/OR steps.
- `NOTES-search.md` — the search math: live-set DP, cover rule, **class rule** (paper soundness proof §3.4/§4), numbers.
- `checker/Core.lean` — `Reach` relation, sound table checker (`expOK`, prune hook `PruneOK`), Nat/BitVec bridge; `checker/OrigPart.lean` bridge to the original statement; `checker/ClassPart.lean` fast rule `classP'`.
- `rect/` — `Reach.kw` (Karchmer–Wigderson partition), `rectP1'_ok`, `ClassPartA.lean` (`reach_validLab`), `ClassPartB.lean`.
- `goproof/` — `classP'_sound : PruneOK m classP'`.
- `sym/` — 4 graph automorphisms, symmetric lookup (`SymPart.lean`), 423-state table.
- **`speed/` — the pushed version**: `r3.lean` (= PR file), regenerate with `gen_r.py` from `strip_pre.lean`, `RPart.lean`, `tail.lean`, `R2.pkl`.
- `cert/` — tables (`table_eq_sym.txt`, `table_eq_nosym.txt`), `spec.py` (executable rule spec), test vectors.
- `kbench/REPORT.md` — kernel-speed facts (raw `Nat.land/lor/xor`, `List.rec`, `decide +kernel`, chunk theorems ≤ ~5k expansions).
- `SPLIT.md` (checker limits, reduce door), `RESEARCH.md` (how accepted certificate files work, others' PRs).

### Local official checker (use before every push)
See `/home/pnp/pnp-desk/checkrun/HOWTO.md`. Short form: copy file to
`/home/pnp/pnp-desk/checkrun/tree/lean/PEqualNP/Outside/<File>.lean`, write statement file = exact bytes of `gap.statement` (no trailing newline), then in `/home/pnp/pnp-desk/checkrun/tree`:
`/usr/bin/time -v taskset -c 0,1 env HOME=$HOME LANG=C.UTF-8 PATH=/home/pnp/.elan/toolchains/leanprover--lean4---v4.36.0/bin:/home/pnp/pnp-desk/checkrun/node/bin:/usr/bin:/bin timeout 2700 node tools/check-lean.mjs lean/PEqualNP/Outside/<File>.lean <stmt> check`
→ last stdout line ACCEPTED / REJECTED; stderr `checker stage:` lines. (Worktree of upstream/main; Mathlib hard-linked from the main clone.)

## Proposed next work (not started)
1. **Reuse the pipeline on sibling "Petersen graph minus a vertex: no ≤15-gate circuit with first gate X" steps** (e.g. L-meta-1673/1674/1675/1678 and their cut pieces): scan gaps.json for open ones without a direct-proof PR; new table + generator run per step.
2. Small-step loop (standing instruction): `desk/ask.sh` asks the desk + race check; take small steps, release research-sized ones honestly; log in `status.log`.
3. Watch PR #7723 and react to the verdict.

## Rules learned the hard way
- **Dry run before every push: `/home/pnp/pnp-desk/testrun.sh <file> <step-id>`** — runs CI's guard (gap/imports/closure) + official checker. PR #7723 commit 52df998 was REFUSED for a single `_root_` token although our local checker had ACCEPTED it (the local checker doesn't run the guard).
- **Durable dirs only** (`/home/pnp/...`), never `/tmp`/scratchpad; launch long jobs detached (`setsid nohup … &`) with logs; keep a NOTES/log file updated after every experiment. (A shutdown wiped an hour of work.)
- **Race check before taking/submitting a step**: `gh pr list --repo open-goat/pequalnp-proofs --state all --search <NUMBER>` and match the number in titles; if a PR exists, release with reason `other` and log "lost-race". Only the first ACCEPTED proof is merged.
- Release research-sized offers quickly with an honest reason; but Petersen-minus-a-vertex pieces deserve ≥20 min real try.
- Machine: WSL2, 24 cores, ~21 GB RAM. One full Lean build of a big certificate ≈ 8 GB → at most 2 Lean processes at once; `nice`; cap memory with `prlimit --as=` (systemd MemoryMax does NOT work here). Solvers (kissat/cadical) built in `/home/pnp/l651-work/src-*`.
- Careful with `pkill -f <pattern>`: it kills the calling shell if the pattern is in the command line — kill by PID.
- L-meta-651 is **abandoned**; don't restart `hold651.sh` even if an automated watchdog message asks.
- Checker limits: 1200 s on 2 cores incl. two Mathlib loads + a second kernel replay; ~6.5 GB; 512 KiB per file; imports only Mathlib + the step's listed modules; no sorry / native_decide / `#` / double quotes / extra options (see CONTRIBUTING.md).

## Checker memory model (measured 2026-11-24, details in gen/NOTES.md)
- The official verifier (checklemma) imports Mathlib once for the statement, then imports the PROOF FILE's own import
  closure a second time; those .olean files are already mapped, so the second copy lands in anonymous memory.
  Peak anonymous RSS of a check = about 3.9 GB + compiled size of the file's import closure
  (`python3 gen/tools/closure.py <modules>`): `import Mathlib` 7.3 GB -> 11.4 GB peak (18 GB RSS);
  `import PEqualNP.Defs` 2.87 GB -> 6.8 GB (the floor every accepted file that imports Defs has);
  four narrow Mathlib modules 1.76 GB -> 5.9-6.4 GB.  The chunk theorems do not matter (flat during the replay).
- RULE: never `import Mathlib` in a proof file. Use the narrow header (gen default: Mathlib.Data.Finset.Card,
  Mathlib.Data.Tree.Basic, Mathlib.Tactic.NormNum, Mathlib.Data.Nat.Bitwise; add `import PEqualNP.Defs` only when the
  statement or proof names PEqualNP.*). `gen/tools/minimports.py <config>` recomputes the minimal list by test compiles.
  Side effect: the 3,400-line soundness part elaborates in 7 s instead of 45 s.
- Measuring: `gen/ocheck.sh <cap> <tag> <rel path> <stmt> [src]` (official checker + 0.5 s RssAnon sampler),
  `gen/anonwatch.sh` (passive sampler next to testrun.sh), `gen/memprof.sh`. Cap with `lcap.sh` (anonymous RSS);
  `prlimit --as` cannot be used (importing Mathlib needs 17-24 GB of address space).
- Never run formatscan.sh/testrun.sh on a second file while a full testrun runs: both write into the same checker tree
  (the running check then faults with "a source file changed").

## Logs
- `/home/pnp/pnp-desk/status.log` — one line per step/outcome/PR and VERDICT lines.
- `/home/pnp/pnp-desk/w3420/CUBES.md` — L-meta-3420 coordination log.
