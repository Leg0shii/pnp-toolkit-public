#!/bin/bash
# lrun.sh <timeout> <file> : wait until no other lean runs, then compile via kbench/run.sh
while pgrep -x lean >/dev/null; do sleep 3; done
exec /home/pnp/pnp-desk/w3420/kbench/run.sh "$@"
