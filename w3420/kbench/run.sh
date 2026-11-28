#!/bin/bash
# usage: run.sh <timeout_s> <file.lean> ; watchdog on anonymous RSS of OUR OWN lean process only
# (file-backed Mathlib mmap excluded), limit 4 GB
TMO=$1; F=$(realpath $2)
cd /home/pnp/pequalnp-proofs/lean
S=$(date +%s.%N)
nice -n 10 timeout $TMO lake env lean "$F" 2>&1 | grep --line-buffered -v "batteries" &
MAX=0
sleep 0.5
mine() { for p in $(pgrep -x lean); do if tr '\0' ' ' < /proc/$p/cmdline 2>/dev/null | grep -qF -- "$F"; then echo $p; return; fi; done; }
while P=$(mine) && [ -n "$P" ]; do
  A=$(awk '/RssAnon/{print $2}' /proc/$P/status 2>/dev/null); A=${A:-0}
  [ "$A" -gt "$MAX" ] && MAX=$A
  if [ "$A" -gt 4000000 ]; then echo "ANON RSS $A kB > 4 GB, killing"; kill -KILL $P; fi
  sleep 0.5
done
wait
E=$(date +%s.%N)
echo "wall: $(echo "$E - $S" | bc) s   maxRssAnon: $MAX kB"
