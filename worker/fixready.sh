#!/bin/bash
# fixready.sh <step id> <fixed proof.lean> [module, for value steps: V_meta_<n>__k<K>]: official checker in the cloud against the posted
# statement (same as ready.sh), then push toolkit branch fix/<id> with fix/<L_file>.lean.
# The PC watcher pushes it as a new commit to our open PR for that step.
set -e
ID=$1; F=$(readlink -f "$2"); MOD=${3:-$(echo "$ID" | tr - _)}
TK=$(dirname "$(dirname "$(readlink -f "$0")")")
NOPUSH=1 bash $TK/worker/ready.sh "$ID" "$F" $3 | tail -2
W=$(mktemp -d); trap 'rm -rf $W' EXIT
cd $TK
mkdir -p $W/fix && cp "$F" $W/fix/$MOD.lean
BLOB=$(git hash-object -w $W/fix/$MOD.lean)
SUB=$(printf '100644 blob %s\t%s.lean\n' $BLOB $MOD | git mktree)
TREE=$(printf '040000 tree %s\tfix\n' $SUB | git mktree)
C=$(git -c user.name=Leg0shii -c user.email=46093332+Leg0shii@users.noreply.github.com commit-tree $TREE -m "fix $ID (official checker ACCEPTED in $(hostname))")
git push -q -f origin $C:refs/heads/fix/$ID
echo "FIX $ID pushed to pnp-toolkit fix/$ID"
