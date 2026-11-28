#!/bin/bash
# anonwatch.sh <csv> <stopfile> : passive sampler.  Every 0.5 s, for the running official checker (node
# tools/check-lean.mjs ...), writes: epoch_s, module file, summed RssAnon kB, summed RssFile kB of its process tree.
# Ends when <stopfile> exists.  Use next to testrun.sh to get the anonymous-RSS peak of each checked file:
#   awk -F, '{ if ($3 > p[$2]) p[$2] = $3 } END { for (m in p) printf "%s %.2f GB\n", m, p[m]/1048576 }' <csv>
CSV=$1; STOP=$2
tree() { local p=$1; echo $p; for c in $(pgrep -P $p); do tree $c; done; }
while [ ! -e "$STOP" ]; do
  for P in $(pgrep -x node); do
    C=$(tr '\0' ' ' < /proc/$P/cmdline 2>/dev/null)
    case "$C" in *check-lean.mjs*) ;; *) continue ;; esac
    [ "$(ps -o comm= -p $(ps -o ppid= -p $P) 2>/dev/null)" = node ] && continue
    M=$(echo "$C" | grep -o 'L_[a-z]*_[0-9]*\.lean' | head -1)
    a=0; f=0
    for p in $(tree $P); do
      set -- $(awk '/^RssAnon/{a=$2} /^RssFile/{f=$2} END{print a+0, f+0}' /proc/$p/status 2>/dev/null)
      a=$((a + ${1:-0})); f=$((f + ${2:-0}))
    done
    echo "$(date +%s),$M,$a,$f" >> "$CSV"
  done
  sleep 0.5
done
