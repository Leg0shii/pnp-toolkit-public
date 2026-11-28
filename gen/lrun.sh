#!/bin/bash
busy() { pgrep -x node -a | grep -q check-lean.mjs; }
# lrun.sh <timeout_s> <file.lean> [log] [big] : compile one file with the project toolchain (dev builds, not the
# official checker).  Rules: every lean process under ~/pnp-toolkit/lcap.sh 8 (anonymous-RSS watchdog, 8 GB; an
# address-space cap cannot be used because importing Mathlib maps > 12 GB), nice -n 10, one of ours at a time (flock),
# at most 2 lean machine-wide; a file marked `big` also waits while an official checker run (check-lean.mjs) is active.
TMO=$1; F=$(readlink -f "$2"); LOG=${3:-/dev/stdout}; BIG=$4
[ "$LOG" != /dev/stdout ] && LOG=$(readlink -f "$LOG")
LOCK=/home/pnp/pnp-toolkit/gen/.lean.lock
if [ -z "$NOLOCK" ]; then exec 9>"$LOCK"; flock 9; fi   # NOLOCK=1: small dev files only (seconds, < 3 GB)
while [ "$(pgrep -x lean | wc -l)" -ge 2 ]; do sleep 5; done
if [ "$BIG" = big ]; then while busy; do sleep 10; done; fi
cd /home/pnp/pequalnp-proofs/lean
S=$(date +%s)
/home/pnp/pnp-toolkit/lcap.sh ${CAP:-8} nice -n 10 timeout "$TMO" lake env lean "$F" > "$LOG" 2>&1
RC=$?
echo "exit $RC wall $(( $(date +%s) - S )) s" >> "$LOG"
exit $RC
