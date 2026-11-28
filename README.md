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
| `native/` | The Rust parts: the search loop `atlas8`, the checker port `g8bn` and the cost counter `g8bv`. See `native/README.md` and Story 2 at the end. |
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

---

## Stories from the run (optional reading)

The two sections below are longer accounts of things that happened during the run. Nothing above depends on
them. Read them if you are curious, skip them if you only want to know what the repository contains.

### Story 1: Getting flagged, and what we built around it

On the first evening, 25 November, the project's desk (the service that hands out steps and the holds on them) paused
our account for about an hour. Its notice said that our agent had sent the same proof again and again. The cause was
on our side. We had just told every part of the system to take a hold for every pull request, and the PC watcher, a
cloud job and two helper processes each claimed and released the same steps, because none of them knew about the
others.

The next afternoon we were paused again, and at first we drew the wrong conclusion. We assumed the desk counted
requests, so we cut our request rate. The pause moved anyway, once at a moment when we had sent no request at all.
The pattern only showed when we lined up the times of our own rejected pull requests against the public pause list:
a pause followed two to three minutes after a burst of our pull requests had been rejected as second proofs of
steps that somebody else had already settled. Seventeen such rejections inside one minute came before one pause,
twenty-six inside two minutes before the next. Accounts that held every step before filing, and saw only a few such
rejections, were never paused. So the problem was never how often we talked to the desk. We were filing proofs for
steps we did not hold, and losing the race in bulk.

A third pause that night came from our own repair: a rule that closed and reopened our late pull requests produced
nineteen rejections in one minute. And in the last night the desk refused a request with a 429 after fourteen
minutes at seven to eight requests a minute, which was well inside the budget we had set ourselves. The gate closed
itself as designed, and then nobody noticed for 110 minutes, because the alarm that should have woken someone had
reached its own run limit.

What we built from this:

- **One door.** `watch/deskgate.py` is a single process on one machine and the only code that may contact the
  desk. Everything else hands its request to the gate. The gate spaces requests (in the end one every 10 seconds),
  keeps a budget per half hour, and has a hard stop: a pause notice, a 403 or a 429 closes it, and only a person
  opens it again. If it cannot read its own state, it treats itself as closed. `watch/desklint.py` fails the
  self-test when any other file contains a desk call.
- **One claimer per step.** `watch/deskguard.py` takes an atomic git ref per step on a shared remote, so two
  machines can never claim the same step, and it carries a shared pause flag that all of them obey.
- **Hold first, then file.** A pull request goes out only for a step we hold, after a race check against a list of
  open pull requests that is a few seconds old. A late pull request of ours is closed once another proof of the
  step is merged, and never closed and reopened.
- **Brakes on rejections.** One rejected pull request of ours halts all filing until someone has read the cause.
- **Test before live.** Every change to the filing path gets a replay against a fake desk (the
  `watch/test_deskgate_*.py` files), a load test, and then one real step before it counts as switched on. Both of
  our worst nights came from changes that skipped this.
- **An alarm for silence.** A check that reports when nothing was filed for a while, because the failures that
  cost us most were the ones where everything looked calm.

### Story 2: The switch to Rust

For three days everything outside Lean was Python. That held until the evening of 27 November, when a new family
arrived in batches of a few hundred: one statement for each 8-vertex graph of a certain kind. Our search for these
was a pure Python loop that needed about five minutes a graph. Others were filing fifty of these rows in ten
minutes.

We set one rule for every port: profile first, move only the hot loop to Rust and keep the Python job around it,
and prove the same output before the new code replaces anything. To prove it we recorded the inputs and outputs of
the Python calls on real work, replayed them through the native code, compared every field, and then compared the
final file byte for byte.

The first port, `native/atlas8`, is 250 lines of Rust without dependencies and was written and tested in about a
quarter of an hour: 1,569 recorded calls with no difference, and 72 seconds a graph where Python took 322. Tuning
(a fast hasher instead of the default one, scans over small vectors instead of a hash set per candidate, link-time
optimisation and native CPU flags) cut the CPU time by another factor of 1.6. Then came the lesson. On the PC the
search now took 84 seconds a graph, but only 11 of 101 graphs gave a usable result. The loop had not been the real
limit. The method was.

The method that worked for this family was not ours. A proof file that was already merged in the public repository
contained a compact checker for these statements, built on arithmetic with big natural numbers, and other
contributors filled it with data for each graph. We wrote a generator for that data. Its slow part was finding the
bound tables, because every attempt meant running the checker inside the Lean kernel, at 50 to 420 seconds a file.
`native/g8bn` is a literal translation of that checker from its Lean definitions to Rust, function by function,
in under 400 lines. On 57 files that we had already compiled it reproduced the tables, in 0.03 to 9.4 seconds a
file. A row was now solved in about ten core-seconds.

That changed more than the speed. Because the native checker runs the same computation as the kernel, we could
file on its result without compiling the file locally, and compile only a sample as an audit. The first pull
request filed this way was merged sixteen minutes after we decided to try it. `native/g8bv` counts the checks that
a finished file will make, which gave us a cost model for the official check (about 60 seconds plus 0.8 seconds
per thousand checker calls, with memory following the largest single check) and told us which rows were too heavy
to file at all. When six-input rows appeared the next morning, the same program with one parameter covered them,
and a new filler was running 22 minutes later.

After that the limit moved once more, this time to GitHub: six pushes a minute to one repository capped us at
about five pull requests a minute until the pushes were bundled.
