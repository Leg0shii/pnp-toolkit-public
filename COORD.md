# COORD — single source of truth for who does what

Every thread/session reads this before starting work and updates it on every state change (commit + push, small
commits, `git pull --rebase` first). Chat messages are for questions only; decisions and claims live here.

## Roles
| Role | Who | Owns |
|---|---|---|
| **Orchestrator** | the cloud project's coordinator thread (P-NP project) | strategy, step assignments, which model/effort a thread uses, start/stop of threads, what gets submitted. Edits the Board and Strategy sections. |
| **PC executor** | session `pnp-31` on the PC (WSL distro `pequalnp`, tmux) | jobs that need the PC: local official checks (testrun.sh), toolkit tooling, machine health (memory, locks, watchdogs). Takes jobs from the Board (column `PC job`). |
| **PC checker/submitter** | session `pequalnp-proofs-be` (PC) | `/home/pnp/pnp-desk/watch` (submission watcher), official checks for `cand/*` branches. |
| **Workers** | cloud threads (and PC session `pequalnp-proofs-9a` when assigned) | one claimed step each: generate → testrun → push `ready/<step>` (or `cand/<step>` if a PC check is needed). |

Submission path: worker pushes branch `ready/<step-id>` adding ONE file `cand/<dir>/L_meta_<n>.lean` (or
`R_meta_<n>_<k>.lean`) → GitHub Actions `.github/workflows/ready.yml` runs guards + official checker (capped like CI)
+ race check → on PASS pushes the file to the fork and opens the PR (needs repo secret `PNP_PAT`; until the repo admin adds
it the workflow stops after the checks and the PC watcher submits). Result line goes to `cand/RESULTS.md`.
Local equivalent: `testrun.sh <file> <step>` (two trees, shared logic in `checkcore.sh`).

## Rules (all threads)
- Claim before work: add/edit your row in the Board with owner + state + UTC time; never work on a step claimed by
  someone else; a claim older than 3 h without update may be taken over by the Orchestrator.
- Before every push of a proof: `python3 survey/survey.py check <id>` (blocking_direct_prs must be empty) and all
  CONTRIBUTING checks (`formatscan.sh`), plus a full `testrun.sh` unless the Orchestrator marks the source TRUSTED.
- PC resources: ≤ 2 official checks at once (two trees: `checkrun/tree`, `checkrun/tree2`, each with its own flock),
  every lean/lake under `lcap.sh 8`, never check out a checker tree by hand.
- Never write the owner's real name anywhere (PRs, commits, files, logs). Commit as
  `Leg0shii <46093332+Leg0shii@users.noreply.github.com>`.
- Model choice (Orchestrator decides per step): Fable for new math only (one at a time); Opus (≤ high) for
  config + generate + testrun; Sonnet for watching, pushing, checking.

## Board
| Step | Owner | State | PR | Updated (UTC) | Notes / PC job |
|---|---|---|---|---|---|
| L-meta-7567 | — | LOST: direct proof #13478 (other author) merged 11:55 UTC; our reduction #13288 closed by intake | #13288 | 2026-11-25 12:20 | delete preproof/13288-1/2/3 |
| L-meta-6246 | — (dropped) | not open on the desk; full proof ~1200 s anyway | — | 2026-11-25 12:55 | glue (shape adjmem) on branch pc/adjmem if it comes back |
| merged (17) | — | done | #7723 #9956 #10345 #10479 #10630 #10672 #10695 #10721 #10952 #10954 #12931 #12944 #12957 #12974 #13263 #13367 #13515 | 2026-11-25 13:00 | 3420 4514 4516 4883 5000 4996 4998 4819 4284 3969 7445 7439 7441 7443 9242 5113 6203 |
| watcher (be) | be | running, submit mode, families [preproof] + ready/* intake; SELF-UPDATING from main, keepalive 30 s | — | 2026-11-25 12:07 | pushes to main that touch watch/ go live within ~20 s after a --selftest; keep main green; don't leave uncommitted edits in /home/pnp/pnp-toolkit (ff-merge would skip) |
| backups (steps gone) | — | passed testrun, lost race / withdrawn | — | — | 4994, 5130, 4663, 3188 in gen/out/ |

## Strategy (Orchestrator)
- Family "Petersen graph minus a vertex": monotone and no-NOT/negated-input shapes are covered by `gen/`; free-NOT
  statements are not (others solve them with ~8,000-line NOT searches).
- Bottlenecks: CI time limit 1200 s (split via reductions), races (pre-prove likely children before the desk posts),
  PC dependency (GitHub Actions submission path in progress).
