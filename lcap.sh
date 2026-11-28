#!/bin/bash
# lcap.sh <limit> <command...>   limit in GB (8, 6.5) or with suffix M (6500M)
# Runs a command (lean, lake, the official checker, ...) and KILLS its whole process tree if the summed
# anonymous RSS (real memory, not mmapped .olean files) exceeds the limit. Use for every lean/lake process.
# Why not prlimit --as: Lean maps all of Mathlib (~12.4 GB of address space on import alone), so an
# address-space cap of 8 GB makes `import Mathlib` fail and one above ~13 GB bounds nothing.
L=${1:?limit}; shift
case $L in *M) LIM_KB=$(( ${L%M} * 1024 ));; *) LIM_KB=$(awk -v g=$L 'BEGIN{printf "%d", g*1024*1024}');; esac
setsid "$@" &
PID=$!
tree() { local p=$1; echo $p; for c in $(pgrep -P $p); do tree $c; done; }
while kill -0 $PID 2>/dev/null; do
  sum=0
  for p in $(tree $PID); do a=$(awk '/^RssAnon/{print $2}' /proc/$p/status 2>/dev/null); sum=$((sum + ${a:-0})); done
  if [ $sum -gt $LIM_KB ]; then
    echo "lcap: anonymous RSS ${sum} kB > ${LIM_KB} kB, killing process group $PID" >&2
    kill -KILL -- -$PID 2>/dev/null; wait $PID 2>/dev/null; exit 137
  fi
  sleep 1
done
wait $PID
