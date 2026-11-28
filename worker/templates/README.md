# STAGED-lane templates

A template is a finished proof whose final theorem still has two placeholders:

- `NAME`      -> the module name, e.g. `L_meta_17213` (replace every occurrence)
- `STATEMENT` -> the desk statement of the step, verbatim (one occurrence, in the last theorem)

Use: a step is known from the feed sentence only (no Lean statement yet), the proof core is written and
compiled ahead, and at listing the watcher fills both placeholders from gaps.json, runs formatscan and
opens the PR. No compile at listing.

## m22-core.lean

"The 2 by 2 matching: every circuit of AND, OR and NOT gates of fan-in at most two that represents it has at
least 3 gates" (L-meta-17213). The core lemma is `core` (generic in the matrix `A`, with `A u v = decide (u = v)`
proved by `decide`). The final theorem closes any of four statement shapes with `first`:

1. `∀ C, FanInTwo C → Represents A C → 3 ≤ C.size`
2. `¬ ∃ C, FanInTwo C ∧ C.size ≤ 2 ∧ Represents A C`
3. `∀ C, FanInTwo C → C.size ≤ 2 → ¬ Represents A C`
4. `∀ s, (∃ C, FanInTwo C ∧ C.size ≤ s ∧ Represents A C) → 3 ≤ s`

All four compiled (8 to 14 s) and passed the guard on 2026-11-25. Fill example:

    sed -e "s/NAME/L_meta_17213/g" m22-core.lean > out.lean   # then replace STATEMENT with the desk text
    # (use python str.replace for STATEMENT: the desk text contains characters sed would misread)

If no shape fits, the compile fails: treat that as an alert, not as a reason to hold the PR back.
