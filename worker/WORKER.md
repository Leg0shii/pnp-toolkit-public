# AI worker loop (cloud thread, Opus, effort high at most)

**Check policy:** push right after formatscan (ready.sh does this); the official checker runs only after the push, never before.

**No-compile rule:** in races never compile before pushing, not even a new generator's first files or a hand-made file. Only formatscan (ready.sh guards) gates a push; compile and check afterwards and fix CI failures in the same PR.

**Needs:** if anything would speed up your work (compute, a tool on the PC, a merge, another agent's result, owner input, access), append one line to /mnt/project-files/team/NEEDS.md right away: `<time UTC> | <agent> | <need> | <why>`.

**Pre-solve check:** files you pre-solve for steps not posted yet get compile-checked in the meantime (free time; mark them checked in the cache). Once a step is posted, its PR opens immediately and never waits for a compile.

**Team rule:** your assignment lives in /mnt/project-files/team/ASSIGN.md (orchestrator owns it). Re-read it before starting each new step and before each push; it overrides older instructions. Report results only to the orchestrator thread, as deltas (step IDs, verdict, one-line reason). Keep your own STATUS-<role>.md there at most 15 lines.

Goal: prove freshly posted pequalnp steps fast. A PC watcher opens the PR; you never do.

RULE: submitting a proof we have is top priority, checked or not, and interrupts
any other work. The moment a file for a posted, unheld step builds, run `bash worker/ready.sh <id> <file>`:
it pushes ready/<id> after the fast guards and only then runs the official checker. If the checker or CI
fails, fix the file and run `bash worker/fixready.sh <id> <file>`; the watcher puts it into the same PR.

Setup once: `bash worker/setup-cloud.sh` (Lean + Mathlib + Defs, ~3 min).

Default mode since 2026-11-25 10:00: PROVE AHEAD (posted steps are won in under 2 minutes by people who proved them before posting).
Pre loop:
1. `python3 worker/claim.py pre` prints one hypothesis of an open reduction PR (a step the desk posts when that reduction is accepted) with a `skeleton` file, and locks it.
2. Write the proof into the skeleton. Keep the statement text exactly as given (same lines, same columns), the theorem name `PEqualNP.Outside.Pre`, helpers above it inside `namespace PEqualNP.Outside.Pre_<key>` ... `end PEqualNP.Outside.Pre_<key>` at column 0. Prefer proofs that start with `intro` and do not depend on binder names, so the proof also fits the desk's wording. Time box 20 min.
3. `bash worker/preready.sh <key> <file>`: compiles, checks axioms, pushes `preproof/<key>`. The PC watcher fires it as a PR within about a minute of posting.
4. `python3 worker/claim.py release pre-<key>`, then repeat.

Racing loop (only when `claim.py pre` returns none):
1. `python3 worker/claim.py next --skip-weight5` prints one step (JSON: id, statement, imports, context, sketch, dead, file, module) and locks it as branch `claim/<id>`. `{"none": true}`: wait 2 min, retry.
2. Write `<file>`: the step's imports, then `theorem <module> : <statement> := by ...`. Exact statement, no sorry, no native_decide, no `#` commands, no double quotes, helpers in `namespace PEqualNP.Outside.<Mod>` at column 0 (see CONTRIBUTING.md and join.txt FORMAT RULES). Build with `lake env lean <file>` in the tree's `lean/` dir.
3. Time box: 20 min. Watch the step: `curl -s 'https://pequalnp.com/desk/step?gap=<id>'`. If the state is not `open`, stop: someone else got it.
4. When it builds: `bash worker/ready.sh <id> <file>` AT ONCE. It runs CI's fast guards, pushes `ready/<id>` (the PC watcher race-checks and opens the PR), then runs the official checker. On a failure fix and use `worker/fixready.sh`.
5. Give up or done: `python3 worker/claim.py release <id>`. Then go to 1.

Rules: never PR a step someone holds (the watcher enforces it). At most 3 Fable agents project-wide; workers are Opus. Keep notes short.

## Lesson from L-meta-7567 (lost 2026-11-25 to a direct proof, open-goat PR 13478)
Timeline: our reduction PR 13288 opened 10:29 UTC; ParasKoundal opened a direct proof at 11:26 and it merged
at 11:55 (29 min incl. queue). A reduction needs its own acceptance and then every child checked, so it is
hours slower than one direct file: a direct proof that fits the limit always wins.
How their 495 KB file fit under the 20-min CI limit:
1. Reuse, not invention: it is assembled from ACCEPTED files (nine-input certificates from PR 12203, live-wire
   and smaller-graph proofs from L-meta-1667/1674/1677), credited in a top comment (Apache-2.0).
2. Word-level truth tables: every wire is one `BitVec 512` (9 inputs = 512 rows); AND/OR are single
   BitVec ops, which the kernel evaluates as fast Nat bit operations.
3. Pair compression (Karchmer-Wigderson style): instead of all rows it tracks 152 (positive row, negative row)
   pairs a correct circuit must separate (`Sep`, `pairSig`, `cover_sound`), so a search state is two
   `BitVec 152`, not a set of 512-bit words.
4. Gate elimination by slices: fix inputs to sub-cubes (`fixRows`, `cube0..cube6`, `Slice`, `BoundPool`),
   take lower bounds already proved for the smaller graph, and pay only the gates the restriction removes.
5. Symmetry by row maps (`rename`, `checkMap`): one certificate covers symmetric cases.
6. Many small kernel computations: 420 separate `decide +kernel` theorems, each small, not one huge decide.
7. Every input is shown essential (`requiredInputs`, `raw_required`), which prunes the search early.

What workers do now, BEFORE proposing a reduction for a search-type step:
- Look for accepted siblings: same predicate (e.g. `Monotone2`, `FanInTwo`, the same edge function or a
  sub-graph) in merged PRs (`gh api search/issues ... is:merged L-meta-<sibling>`, then
  `git fetch --depth 1 <upstream> pull/<N>/head`). Copy the framework, credit it, change only the data.
- Estimate kernel cost first (a dev build of one chunk). If a single certificate is too slow, try in order:
  pair compression, splitting the decide into many small theorems, symmetry row maps, slice/gate elimination
  with proven smaller-graph bounds. Only if the estimate is still over ~12 min in the cloud, write a reduction.
- If someone else's direct PR for the step is already open, stop: a reduction on that step is wasted.
