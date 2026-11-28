#!/bin/bash
# usage: lrun.sh <timeout_s> <file.lean>   (file may `import W3420Base`, and `import ClassFast` after lib build)
F=$(realpath $2)
cd /home/pnp/pequalnp-proofs/lean
test -e /home/pnp/pnp-desk/w3420/PAUSE_LEAN && { echo PAUSED; exit 3; }
AV=$(free -g | awk '/Mem/{print $7}')
if [ "$AV" -lt 6 ]; then echo "only $AV GB available, not starting"; exit 3; fi
LP=$(lake env printenv LEAN_PATH 2>/dev/null):/home/pnp/pnp-desk/w3420/reachlab2/lib
S=$(date +%s.%N)
( LEAN_PATH=$LP nice -n 10 timeout $1 lean $3 $4 $5 $6 "$F" 2>&1 | grep -v batteries ) &
sleep 0.5
while true; do
  P=$(pgrep -f "lean .*$F" | head -1); [ -z "$P" ] && break
  A=$(awk '/RssAnon/{print $2}' /proc/$P/status 2>/dev/null); A=${A:-0}
  if [ "$A" -gt 3500000 ]; then echo "ANON RSS $A kB > 3.5 GB, killing"; kill -KILL $P; fi
  if test -e /home/pnp/pnp-desk/w3420/PAUSE_LEAN; then echo "PAUSE requested, killing"; kill -KILL $P; fi
  sleep 0.5
done
wait
E=$(date +%s.%N)
echo "wall: $(echo "$E - $S" | bc) s"
