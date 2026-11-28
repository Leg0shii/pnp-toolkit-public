# Table worker (cloud thread, Opus, effort high at most)

Tables are whole batches of one statement shape with different numbers (Table 1a masks, circuit sizes,
pigeonhole refutations, rectangle covers). A batch of 50-150 is cleared by others within about an hour of
posting, by copying the first accepted file and swapping the data. The PC watcher family
`watch/families/circtable.py` now fires the witness side and the 5-by-5 mask lower bound automatically.
What is missing is the LOWER-BOUND side of other shapes. Your job: build that generator, not race steps.

Task 1 (now): `table/lrat_neg.py` for monotone lower bounds of any size:
`¬ PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => (M : ℕ).testBit (n * u.val + v.val)) s`
(and the monotone `HasCircuitSize`-style shapes with Monotone2). Plan:
- Rows = the oneEach points (inputs with one left and one right vertex on). Encode with the root
  definitions in `lean/PEqualNP/Defs/LratEncoding.lean` (`enc2`, `enc2Cube`), get an UNSAT proof per cube
  from CaDiCaL (`pip install python-sat`, or the cadical binary) as LRAT.
- Lean file = the general link lemma of accepted L-meta-3208 (monotone circuit with at most s gates
  agreeing on rows makes enc2 satisfiable) copied in (Outside files cannot be imported), plus the
  certificate checks in the shape of accepted L-meta-3644 / L-meta-3646. Credit both in a top comment
  (same repository, Apache-2.0). No native_decide.
- Measure: kernel time per instance must stay well under the 20-min CI limit (aim < 3 min); if not, split
  into many small `decide +kernel` theorems (see the L-meta-7567 lesson in WORKER.md).
- Test on a merged instance first (e.g. L-meta-9460 mask 7580827, s = 10, which tb-16's template also
  proves), then on any open, unheld ¬RepSize step: `bash worker/ready.sh <id> <file>` (pushes at once, then the official checker;
  pushes ready/<id>; the PC watcher opens the PR).
- Then wire it into circtable.py as family `rep_neg_lrat` ON A BRANCH (`table-lrat`), never main: main's
  watch/ goes live on the PC within seconds. Ask the coordinator to have the PC thread selftest and merge.

Rules: submit first (interrupts other work), fix later with fixready.sh; race-check (ready.sh does), CONTRIBUTING checks, Leg0shii identity only, no real names,
no model names in commits. Time box: 2 h; report what works and its kernel time.
