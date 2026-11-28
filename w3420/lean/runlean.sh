#!/bin/bash
# usage: runlean.sh <rss_limit_kb> <timeout_s> <file.lean>   (runs lean on one file with an RSS watchdog)
LIM=$1; TMO=$2; F=$3
cd /home/pnp/pequalnp-proofs/lean
nice -n 10 timeout $TMO lake env lean "$F" &
PID=$!
while kill -0 $PID 2>/dev/null; do
  RSS=$(ps -o rss= --ppid $PID -p $PID 2>/dev/null | awk '{s+=$1} END{print s+0}')
  # include grandchildren
  for c in $(pgrep -P $PID); do for g in $(pgrep -P $c); do r=$(ps -o rss= -p $g 2>/dev/null); RSS=$((RSS + ${r:-0})); done; done
  if [ "$RSS" -gt "$LIM" ]; then echo "RSS watchdog: $RSS kB > $LIM kB, killing"; pkill -KILL -P $PID; kill -KILL $PID; fi
  sleep 2
done
wait $PID
echo "exit: $?"
