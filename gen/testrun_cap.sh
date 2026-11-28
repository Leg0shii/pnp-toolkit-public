#!/bin/bash
# testrun_cap.sh = ~/pnp-toolkit/testrun.sh with the checker under lcap ${LCAP:-7.5} GB (anonymous RSS) instead of 8;
# regenerate with: sed "s|lcap.sh 8 |lcap.sh \${LCAP:-7.5} |" ../testrun.sh > testrun_cap.sh
# testrun.sh <proof.lean> <step id, e.g. L-meta-3420> [--quick]
# Dry run of the CI pipeline for one proof file, using CI's OWN scripts from current upstream main:
#   1. guard 'gap'     : step still posted, statement/imports/kind exactly as CI reads them
#   2. guard 'imports' : format/token rules (the step that refused _root_), imports, file name, size
#   3. guard 'closure' : the listed imports resolve in the base tree
#   4. (unless --quick) the official checker tools/check-lean.mjs on 2 cores, like CI
# Exit 0 only if every step passes (and the checker prints ACCEPTED). Logs in /home/pnp/pnp-desk/checkrun/testruns/.
# This script picks and locks a checker tree and moves it to upstream main; the checks themselves are checkcore.sh
# (shared with the GitHub Actions workflow .github/workflows/ready.yml).
F=$(readlink -f "$1"); ID=$2; QUICK=$3
T=/home/pnp/pnp-desk/checkrun/tree; NODE=/home/pnp/pnp-desk/checkrun/node/bin/node
# one user of the checker tree at a time (the watcher's formatscan, testrun, ocheck.sh): checkout/clean of the tree
# must never happen under a running official check
# --quick (formatscan) must not wait ~20 min behind a full check: if the lock is busy it runs the guards on the tree
# as it is (no clean, no checkout; it only adds its own file under Outside/), which is enough for the guards.
# Two checker trees (tree, tree2), one lock each: full runs take the first free tree, so two checks can run in
# parallel (memory: ~7 GB each). --quick keeps the old behaviour on tree 1 (shared, no clean) when it is busy.
CR=/home/pnp/pnp-desk/checkrun
SHARED=
if [ "$QUICK" = "--quick" ]; then
  # quick runs (formatscan) may run many at once: they hold qtree.lock SHARED while reading tree 1; only a quick
  # run that finds no other reader and no full check refreshes the tree (exclusive), then downgrades to shared.
  exec 7>$CR/qtree.lock
  if flock -x -n 7; then
    exec 8>$CR/tree.lock
    flock -n 8 || { SHARED=1; flock -s 7; }
  else
    flock -s 7; SHARED=1
  fi
else
  while :; do
    exec 8>$CR/tree.lock;  if flock -n 8; then T=$CR/tree;  break; fi
    if [ -d $CR/tree2 ]; then exec 8>$CR/tree2.lock; if flock -n 8; then T=$CR/tree2; break; fi; fi
    sleep 15
  done
  # never start a third official check (memory): wait while two are running
  while [ $(pgrep -x node -a | grep -c check-lean.mjs) -ge 2 ]; do sleep 15; done
fi
TC=/home/pnp/.elan/toolchains/leanprover--lean4---v4.36.0/bin
LOG=/home/pnp/pnp-desk/checkrun/testruns/$ID-$(date +%Y%m%d-%H%M%S); mkdir -p $LOG/in
fail(){ echo "FAIL: $*" | tee -a $LOG/result; exit 1; }

# keep the checker tree on current upstream main (Mathlib stays hard-linked if the manifest is unchanged)
# one upstream fetch at a time machine-wide (parallel formatscans raced on refs/remotes/upstream/main), at most one
# per 60 s; a run that finds a fresh fetch just uses it
( flock 6
  ST=/home/pnp/pnp-desk/checkrun/upstream.fetched
  if [ ! -f $ST ] || [ $(( $(date +%s) - $(stat -c %Y $ST) )) -gt 60 ] || [ "$QUICK" != "--quick" ]; then
    ok=0; for i in 1 2 3; do git -C /home/pnp/pequalnp-proofs fetch -q upstream && { touch $ST; ok=1; break; }; sleep $((i * 3)); done; [ $ok = 1 ]
  fi ) 6>/home/pnp/pnp-desk/checkrun/upstream.fetch.lock || fail "git fetch"
NEW=$(git -C /home/pnp/pequalnp-proofs rev-parse upstream/main)
# remove untracked proof copies left by earlier runs (they block the checkout once upstream adds that file)
if [ -z "$SHARED" ]; then
  # tree 1 is also read by quick runs: wait for them (exclusive qtree.lock) around clean + checkout
  if [ "$T" = "$CR/tree" ] && [ "$QUICK" != "--quick" ]; then exec 7>$CR/qtree.lock; flock -x 7; fi
  git -C $T clean -q -f -- lean/PEqualNP/Outside/ 2>/dev/null
  git -C $T checkout -q -f --detach $NEW || fail "checkout tree"
  if [ "$QUICK" = "--quick" ]; then flock -s 7; flock -u 8; elif [ "$T" = "$CR/tree" ]; then flock -u 7; fi
fi
CORES=0,1; [ "$T" = "$CR/tree2" ] && CORES=2,3
# the checks (guards, CONTRIBUTING rules, official checker); fd 8 (this tree's flock) stays held across exec
NODE=$NODE TC=$TC CHECK_WRAP="/home/pnp/pnp-toolkit/lcap.sh ${LCAP:-7.5} taskset -c $CORES" \
  exec /home/pnp/pnp-toolkit/checkcore.sh "$F" "$ID" "$T" "$LOG" "$QUICK"
