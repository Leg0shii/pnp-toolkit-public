#!/bin/bash
# bench.sh <P> <K> <count> <offset> [res] [import]: kernel time of rule P on test vectors
cd /home/pnp/pnp-desk/w3420/reachlab2
python3 py/gen_bench.py "$@" > bench/cur.lean 2>/dev/null
echo -n "$* : "; ./lrun.sh 600 bench/cur.lean | grep -E "error|type checking took|false" | tr '\n' ' '; echo
