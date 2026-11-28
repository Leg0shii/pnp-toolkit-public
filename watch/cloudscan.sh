#!/bin/bash
# cloudscan.sh <proof.lean> <step id>: formatscan for the cloud backup (fork workflow backup.yml), where the PC's
# checker trees (testrun.sh) do not exist. Same checks: checkcore.sh --quick (CI's own guard: gap, imports/format,
# closure + CONTRIBUTING rules) against $PNP_SCAN_TREE, a clone of open-goat main refreshed at most every 5 min.
# REL_OVERRIDE (value steps) passes through from watch.py. Exit 0 = passes.
TK=$(dirname "$(dirname "$(readlink -f "$0")")")
T=${PNP_SCAN_TREE:?PNP_SCAN_TREE must name a clone of open-goat main}
( flock -x 9
  st=$T/.git/cloudscan.fetched
  if [ ! -f $st ] || [ $(( $(date +%s) - $(stat -c %Y $st) )) -gt 300 ]; then
    git -C $T fetch -q --depth=1 origin main && git -C $T checkout -q -f --detach FETCH_HEAD && git -C $T clean -q -f -- lean/PEqualNP/Outside/ && touch $st
  fi ) 9>$T/.git/cloudscan.lock
L=$(mktemp -d)
( flock -s 9; NODE=$(command -v node) bash "$TK/checkcore.sh" "$1" "$2" "$T" "$L" --quick ) 9>$T/.git/cloudscan.lock
rc=$?
rm -rf "$L"
exit $rc
