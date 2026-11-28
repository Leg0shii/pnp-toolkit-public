# pnp-toolkit

> **Disclaimer.** This is an independent, unofficial project. I am **not associated with pequalnp.com**, its makers, or the
> `open-goat/pequalnp-proofs` repository. I took part as an outside contributor (GitHub: `Leg0shii`). Nothing in this
> repository is endorsed, reviewed or supported by them, and it says nothing official about their project.

This is the working toolkit I used to contribute machine-checked Lean 4 proofs to the public proof effort at
pequalnp.com between 25 and 28 November 2026. It is published as a snapshot for anyone who is curious how such a
run can be organised. It is not maintained.

## What we did

pequalnp.com cuts its work into small proof steps (ids like `L-meta-N`, `L-lib-N`, `V-meta-N`). A contributor proves a
step in a single self-contained Lean 4 file and files it as a pull request to `open-goat/pequalnp-proofs`. An intake
bot runs the official checker on the file, accepted files are merged, and a leaderboard counts steps and points.

"We" here means one person, one home PC, and a team of AI coding agents (Claude Code sessions in the cloud) that
wrote almost all of the code in this repository. Over four days the setup filed about 1,400 accepted proofs and
27,089 points.

**For a while we were #1 on the leaderboard in both points and proofs.** In the night of 28 November 2026 the
account `Leg0shii` led the proof count for about two hours and the points table for about an hour and a half, both
at once from roughly 01:25 to 02:55 UTC. A snapshot at 02:58 UTC showed 25,861 points and 1,308 proofs, ahead of
second place in both. We were in third place on points when we stopped later that morning.

The idea that carried most of the run: steps are released in **families**. Many steps share one statement shape
and differ only in a table, a graph or a bound. So instead of proving steps one at a time, we wrote one generator
per family:

1. A search outside Lean (SAT solver, exhaustive search, or a small Rust or C++ program) finds a witness or a
   certificate for the step: a circuit, a cover, a refutation, a bound table.
2. A generator writes that certificate into a Lean file together with a small checker whose correctness is proved
   once. The Lean kernel then only has to evaluate the checker on the data.
3. Guards check the file against the contribution rules (exact statement text, size limit of 512 KiB, allowed
   axioms, format scan), a race check looks for an earlier pull request on the same step, and the file is filed.

Around that sat the plumbing that turned out to matter as much as the mathematics: seeing new steps quickly, taking
a step from the project's desk before proving it, never exceeding the request rates, noticing rejected pull requests,
and stopping everything at once when something looked wrong.

## What is in here

| Path | What it is |
|---|---|
| `watch/watch.py` | The watcher that ran on the PC. It polls the step list, matches each new step to a family, runs the generator, applies the guards and the race check, and opens the pull request. |
| `watch/families/` | One module per step family (circuit tables, masks, two-literal tables, six-input functions, pigeonhole rows, graph properties, and others). |
| `watch/deskgate.py`, `watch/deskguard.py` | The single door to the project's desk: request spacing, a budget per half hour, a shared pause and a hard stop. The `test_deskgate_*.py` files replay its cases against a fake desk, with no network. |
| `table/` | Generators and search code for the table families (SAT encodings, circuit search, emitters, Lean templates). |
| `gen/` | Earlier generators, development notes (`gen/NOTES.md`), memory and timing measurements, the circuit search `csearch`. |
| `w3420/` | The pipeline for one large step, `L-meta-3420`: the search, a Lean checker with soundness proofs, kernel speed measurements (`kbench/REPORT.md`) and notes on splitting (`SPLIT.md`). |
| `worker/` | The loop for the cloud workers: pick a step, lock it, check the file, hand it over on a `ready/<id>` branch. |
| `.github/workflows/ready.yml` | Checks one proof file on a GitHub runner the same way the local test run does. |
| `pre/`, `survey/` | Proving ahead of time from open reduction pull requests, and the survey and race check for open steps. |
| `cache/` | Compressed proof files that were built ahead of time, keyed by statement. |
| `wiki/` | Short notes: step families (`families.md`), checker limits (`ci.md`), data sources (`data.md`), and what did not work (`dead-ends.md`). |
| `COORD.md`, `HANDOFF.md` | Team notes from the run, kept as they were. |
| `testrun.sh`, `formatscan.sh`, `checkcore.sh`, `checkrun/HOWTO.md` | Running the official checker and the format scan locally. |

## What we learned

- **Families beat single proofs.** Almost all accepted steps came from generators. A proof found by hand for one
  step was rarely worth the time compared with a generator that covers a few hundred.
- **Keep the Lean side small.** A checker that the kernel evaluates on data, with the search done outside Lean, was
  the only route that stayed inside the limits for file size and check time. Where the certificate itself was too
  big, no trick saved the step (see `wiki/dead-ends.md`).
- **Being first matters more than being fast to compile.** On contested steps the first pull request usually won, so
  the time from a step appearing to a pull request being open decided more than anything else.
- **Limits are part of the problem.** File size, check time, memory on the checker and request rates shaped every
  design choice. Several families were dropped only because their files or their check times were over a limit.
- **Automation needs brakes.** A single gate for all outside requests, a hard stop that any part can pull, and an
  alarm for "nothing was filed" caught more trouble than any amount of care in the individual scripts.

## State of this snapshot

- This is one commit without history. Personal details and internal conversation notes were removed.
- The scripts will not run unchanged. They expect a local Mathlib build, a checkout of the proofs repository,
  paths such as `/home/pnp/...` and `/mnt/project-files/team/...`, and a message bus whose address is now a
  placeholder (`example.upstash.io`).
- Names such as "Lead", "PC", "W5" or "w12" in comments are the roles of the agents and machines in the run.
- If you take part in the project yourself, read its own rules first and keep to its request limits. The gate in
  `watch/deskgate.py` exists because that is easy to get wrong.
