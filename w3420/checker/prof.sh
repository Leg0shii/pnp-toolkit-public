#!/bin/bash
# prof.sh <file> : compile with profiler, anonymous memory capped by ulimit
F=$(realpath $1); cd /home/pnp/pequalnp-proofs/lean
while pgrep -x lean >/dev/null; do sleep 2; done
( nice -n 10 timeout 3000 lake env lean -Dprofiler=true -Dprofiler.threshold=${2:-2000} "$F" 2>&1 | grep -v batteries )
