# STAGED lane (PC watcher, 2026-11-26)

Goal: < 5 s from listing to PR for a step we solved before it was listed.

Worker drop-in (no new tool): push the finished file as `ready/<ID>` the moment it exists, EVEN BEFORE the desk lists
the step, exactly as usual:

    STAGE_IMPORTS='["PEqualNP.Defs"]' bash worker/ready.sh L-meta-<N> path/to/L_meta_<N>.lean   # unlisted step
    bash worker/ready.sh L-meta-<N> path/to/L_meta_<N>.lean                                   # listed step

(ready.sh refuses an unlisted step unless STAGE_IMPORTS gives the predicted imports: the gap guard needs a listed step;
the other guards and the checker still run.)

What the PC does with it:
- step not listed yet: the ready/ branch is KEPT (no READY-DROP any more) and its file is committed on upstream main and
  pushed to fork branch `L-meta-<N>` right away (log `STAGED`);
- feed predictions (watch/feed.py) that finish before listing are staged the same way;
- at listing (fast lane 5 s / feed gaps poll 2 s): formatscan, race check from the shared taken cache, then only
  `gh pr create` (log `FORK-STAGED ... PR only`). No desk call, no per-step search.
- the posted statement must equal the predicted one (feed checks; for ready/ the file's theorem must match the posted
  statement or the CI rejects it, so push ready/ only for statements you know).
- the format scan (guards imports/format, CONTRIBUTING rules, closure; the gap guard needs a listed step) runs ONCE
  at staging, with the predicted imports; a file that fails is dropped with STAGE-SCAN-FAIL in status/alerts. At
  listing a staged, unchanged file whose predicted statement equals the listed one skips the scan: PR only.

TEMPLATE variant (feed-ahead proofs that know the feed sentence but not the Lean statement): use the placeholders of
worker/templates/README.md (`PEqualNP.Outside.NAME` everywhere + `STATEMENT` in the last theorem) or the literal
`@@STATEMENT@@` where the theorem's statement goes and push it as ready/<ID> as above. It is not staged (log
STAGE-TEMPLATE); at listing the watcher puts the desk's statement in, runs the format scan (this variant only), pushes
and opens the PR. Use a final tactic that tolerates small statement shape changes.

Kill switch: WATCH_STAGE=0.
