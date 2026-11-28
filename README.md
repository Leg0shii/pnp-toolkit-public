# pnp-toolkit

Private working toolkit for contributing Lean 4 proofs to pequalnp.com (repo open-goat/pequalnp-proofs) as Leg0shii.

- `HANDOFF.md`: current state, rules learned, checker limits. Read first.
- `w3420/`: the L-meta-3420 pipeline (direct proof, PR open-goat/pequalnp-proofs#7723). Search math in `NOTES-search.md`; C++ exhaustive DP in `search/`; Lean checker and soundness proofs in `checker/`, `rect/`, `goproof/`, `sym/`; the submitted generator in `speed/` (`gen_r.py`); kernel-speed facts in `kbench/REPORT.md`; checker limits in `SPLIT.md`.
- `checkrun/HOWTO.md`, `testrun.sh`: run the official checker locally (needs the Mathlib build on the PC). The CI also runs a format scan before building (no `_root_`, `#`, double quotes, extra attributes or options); run it too.
- `ask.sh`, `beat.sh`: desk request and lease heartbeat, both behind `watch/deskgate.sh` (shared pause + rate limit). `ask.sh` is off unless `ASK_DESK=1`; the watcher claims through `watch/deskguard.py`.
- `survey/survey.py`: `python3 survey.py [family...]` lists open positive steps with no direct-proof PR; `python3 survey.py check L-meta-N` is the race check. Run it before claiming a step and again before pushing.

Every submitted proof file must be self-contained (imports only Mathlib and the step's listed modules, at most 512 KiB), so shared code here is copied or generated into each file, never imported.
- `watch/watch.py` (PC, no AI): polls the step list every 45 s, takes only steps nobody holds with no open PR (project rule), runs family generators in `watch/families/` (`_autotac.py` is a tactic battery, disabled: it closed 0 of 24 recently merged steps), picks up AI workers' files from `ready/*` branches, then formatscan -> (official check unless trusted) -> race check -> PR from a separate worktree. `--observe` / `--dry-run` modes. Log and state in `~/pnp-desk/watch/`.
- `worker/` (cloud AI workers): `WORKER.md` loop, `setup-cloud.sh`, `claim.py` (pick freshest candidate + lock via `claim/<id>` branch), `ready.sh` (official checker in the cloud, then push `ready/<id>`).
