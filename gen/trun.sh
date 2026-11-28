#!/bin/bash
busy() { pgrep -x node -a | grep -q check-lean.mjs; }
# trun.sh <file.lean> <step-id> <log> : full official dry run (testrun_cap.sh = testrun.sh with lcap ${LCAP:-7.5}), serialised with our dev builds (flock) and
# started only when no other official check (check-lean.mjs) and no other lean runs.
LOG=$(readlink -f "$3")
exec 9>/home/pnp/pnp-toolkit/gen/.lean.lock; flock 9
while busy || [ "$(pgrep -x lean | wc -l)" -ge 1 ]; do sleep 10; done
S=$(date +%s)
nice -n 10 /home/pnp/pnp-toolkit/gen/testrun_cap.sh "$1" "$2" > "$LOG" 2>&1
RC=$?
echo "exit $RC wall $(( $(date +%s) - S )) s" >> "$LOG"
exit $RC
