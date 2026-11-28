#!/bin/bash
# memprof.sh <cap_GB> <csv> <command...> : run a command under ~/pnp-toolkit/lcap.sh <cap_GB> and sample, twice a
# second, the summed RssAnon / RssFile (kB) of all descendant processes into <csv> (t_s,anon_kB,file_kB,nproc).
# Prints the peaks at the end.  Used to profile the official verifier (checklemma).
CAP=$1; CSV=$(readlink -f "$2"); shift 2
/usr/bin/time -v /home/pnp/pnp-toolkit/lcap.sh "$CAP" "$@" &
PID=$!
tree() { local p=$1; echo $p; for c in $(pgrep -P $p); do tree $c; done; }
T0=$(date +%s.%N); : > "$CSV"
while kill -0 $PID 2>/dev/null; do
  a=0; f=0; n=0
  for p in $(tree $PID); do
    set -- $(awk '/^RssAnon/{a=$2} /^RssFile/{f=$2} END{print a+0, f+0}' /proc/$p/status 2>/dev/null)
    a=$((a + ${1:-0})); f=$((f + ${2:-0})); n=$((n + 1))
  done
  echo "$(echo "$(date +%s.%N) - $T0" | bc | cut -c1-7),$a,$f,$n" >> "$CSV"
  sleep 0.5
done
wait $PID; RC=$?; exec 1>&2
awk -F, '{ if ($2 > pa) { pa = $2; ta = $1 } if ($3 > pf) pf = $3 } END { printf "memprof: peak anon %.2f GB at t=%ss, peak file-backed %.2f GB, samples %d\n", pa/1048576, ta, pf/1048576, NR }' "$CSV"
exit $RC
