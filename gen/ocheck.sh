#!/bin/bash
busy() { pgrep -x node -a | grep -q check-lean.mjs; }
# ocheck.sh <cap_GB> <tag> <rel path in checker tree> <statement file> [source.lean to copy there first]
# One run of the OFFICIAL checker (tools/check-lean.mjs, 2 cores, like testrun.sh step 4) under the anonymous-RSS
# watchdog with the given cap, with a 0.5 s RssAnon/RssFile sampler (memprof.sh).  For measurements (cap 14) and for
# the 6.5 GB acceptance run.  Waits until no other checker / lean runs.  Output: mem/<tag>.{out,err,csv}.
CAP=$1; TAG=$2; REL=$3; STMT=$(readlink -f "$4"); SRC=$5
G=/home/pnp/pnp-toolkit/gen; T=/home/pnp/pnp-desk/checkrun/tree; NODE=/home/pnp/pnp-desk/checkrun/node/bin/node
TC=/home/pnp/.elan/toolchains/leanprover--lean4---v4.36.0/bin
exec 9>$G/.lean.lock; flock 9
exec 8>/home/pnp/pnp-desk/checkrun/tree.lock; flock 8
while busy || [ "$(pgrep -x lean | wc -l)" -ge 1 ] || pgrep -x checklemma > /dev/null; do sleep 10; done
[ -n "$SRC" ] && cp "$SRC" $T/$REL
busy || rm -rf $T/lean/.lake/check.lock
mkdir -p $G/mem
( cd $T && $G/memprof.sh "$CAP" $G/mem/$TAG.csv taskset -c 0,1 env HOME=$HOME LANG=C.UTF-8 \
    PATH=$TC:$(dirname $NODE):/usr/bin:/bin timeout 2700 $NODE tools/check-lean.mjs $REL "$STMT" ${MODE:-check} \
    > $G/mem/$TAG.out 2> $G/mem/$TAG.err )
echo "--- $TAG (cap $CAP GB)"
tail -1 $G/mem/$TAG.out | cut -c1-160
grep -E 'checker stage|lcap|Elapsed|Maximum resident|FAULT' $G/mem/$TAG.err | sed 's/^\s*//'
grep -h memprof $G/mem/$TAG.out $G/mem/$TAG.err
