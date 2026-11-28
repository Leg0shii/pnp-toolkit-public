#!/bin/bash
# formatscan.sh <proof.lean> <step-id>: the CI refusal step locally, before any build (seconds).
# = testrun.sh --quick: CI's own outside-guard.mjs (gap, imports/format, closure) from current upstream main,
#   plus the CONTRIBUTING.md rules the guard does not enforce (comment format, column-0 namespace/end, no
#   instances/simp helpers; warns on own types). Exit 0 = passes. Run before EVERY push.
exec "$(dirname "$(readlink -f "$0")")/testrun.sh" "$1" "$2" --quick
