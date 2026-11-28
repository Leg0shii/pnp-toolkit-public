#!/bin/bash
# ready.sh <step id> <proof.lean> [module, for value steps: V_meta_<n>__k<K>]
# Cloud or PC: run CI's guards and the official checker on the file, and only if ACCEPTED push it to
# pnp-toolkit branch ready/<step id> (file ready/<L_file>.lean) AND to the fork's ready/<step id> (cloud PR:
# the fork's Actions workflow cloud-pr.yml opens the PR without the PC; FORK_READY=0 skips it). The PC watcher
# (watch.py) is the fallback: it re-runs the race check and opens the PR if no PR exists yet. Never opens a PR itself.
# Needs: a clone of open-goat/pequalnp-proofs at upstream main with `lake build PEqualNP.Defs` done
# ($PNP_TREE, default /home/user/pequalnp-proofs), lean+lake on PATH, node.
set -e
export PATH=/opt/lean/lean-4.36.0-linux/bin:$PATH
[ -x "$HOME/.elan/bin/lake" ] || export PEQUALNP_REAL_LAKE=/opt/lean/lean-4.36.0-linux/bin/lake
ID=$1; F=$(readlink -f "$2"); MOD=${3:-$(echo "$ID" | tr - _)}   # 3rd arg: module for value steps (V_meta_<n>__k<K>)
TK=$(dirname "$(dirname "$(readlink -f "$0")")")
T=${PNP_TREE:-/home/user/pequalnp-proofs}
REL=lean/PEqualNP/Outside/$MOD.lean
W=$(mktemp -d); trap 'rm -rf $W; rm -f "$T/$REL"' EXIT
curl -sSf https://data.pequalnp.com/data/desk/gaps.json -o $W/gaps.json
G=$T/.github/scripts/outside-guard.mjs
if [ -n "$STAGE_IMPORTS" ]; then
  # STAGED lane (worker/STAGED.md): the step is not listed yet. The gap guard is skipped; the other guards run against
  # the predicted imports (JSON list, e.g. '["PEqualNP.Defs"]'). The file must carry the statement the desk will post.
  echo "$STAGE_IMPORTS" > $W/imports.json; echo check > $W/gap.kind; echo "gap guard skipped (STAGE_IMPORTS, unlisted step)"
else
node $G gap $W/gaps.json "$ID" "$REL" $W check > $W/g.log 2>&1 && ! grep -q REFUSED $W/g.log || { cat $W/g.log; echo "FAIL guard gap (step no longer posted? for an unlisted step set STAGE_IMPORTS, see worker/STAGED.md)"; exit 1; }
fi
node $G imports "$F" $W/imports.json "$REL" "$(cat $W/gap.kind)" > $W/i.log 2>&1 && ! grep -q REFUSED $W/i.log || { cat $W/i.log; echo "FAIL guard format/imports"; exit 1; }
[ -e "$T/$REL" ] && { echo "FAIL $REL already exists in the tree (someone's proof merged?)"; exit 1; }
cp "$F" "$T/$REL"
node $G closure $T $W/imports.json "$REL" $W "$(cat $W/gap.kind)" > $W/c.log 2>&1 && ! grep -q REFUSED $W/c.log || { cat $W/c.log; echo "FAIL guard closure"; exit 1; }
push_ready() {
# LEASE_FIRST=1 (Lead 14:36): fork ready/<ID> only, commit message with the word lease-first: the cloud opener claims
# BEFORE any PR and opens none if the claim is refused or the step is held; no toolkit ready/ (the PC fallback would
# open a PR without a lease)
if [ "${LEASE_FIRST:-0}" = 1 ]; then push_fork_ready "$1 lease-first" || true; return 0; fi
# push ready/<ID>: a fresh orphan commit holding only the file
( cd $TK
mkdir -p $W/r/ready && cp "$F" $W/r/ready/$MOD.lean
BLOB=$(git hash-object -w $W/r/ready/$MOD.lean)
SUB=$(printf '100644 blob %s\t%s.lean\n' $BLOB $MOD | git mktree)
TREE=$(printf '040000 tree %s\tready\n' $SUB | git mktree)
C=$(git -c user.name=Leg0shii -c user.email=46093332+Leg0shii@users.noreply.github.com commit-tree $TREE -m "ready $ID ($1 in $(hostname))")
git push -q -f origin $C:refs/heads/ready/$ID
echo "READY $ID pushed to pnp-toolkit ready/$ID" )
[ "${FORK_READY:-1}" != 1 ] || push_fork_ready "$1" || true
return 0
}
push_fork_ready() {
# cloud PR: the same file as ready/<MOD>.lean on top of the fork's main, pushed to the fork as ready/<ID>. The fork's
# GitHub Actions workflow cloud-pr.yml runs guards + race check and opens the PR without the PC (about a minute).
# The toolkit ready/<ID> above stays the fallback: the PC watcher submits it if no PR exists for the step yet.
# A separate bare repo (never the toolkit clone: a --depth fetch there would make it shallow). FORK_READY=0 skips this.
( FG=${PNP_FORK_GIT:-$HOME/.cache/pnp-fork-ready.git}; FORK=${PNP_FORK:-https://github.com/Leg0shii/pequalnp-proofs-fork}
[ -d "$FG" ] || git init -q --bare "$FG" || exit 0
cd "$FG"
timeout 120 git fetch -q --depth=1 "$FORK" +main:refs/heads/forkmain || { echo "WARN fork main fetch failed: the PC watcher submits $ID"; exit 0; }
FM=$(git rev-parse refs/heads/forkmain)
B=$(git hash-object -w "$F")
export GIT_INDEX_FILE=$W/fork.idx
git read-tree $FM && git update-index --add --cacheinfo 100644,$B,ready/$MOD.lean && T2=$(git write-tree) || exit 0
unset GIT_INDEX_FILE
C2=$(git -c user.name=Leg0shii -c user.email=46093332+Leg0shii@users.noreply.github.com commit-tree $T2 -p $FM -m "ready $ID ($1 in $(hostname))")
timeout 120 git push -q -f "$FORK" $C2:refs/heads/ready/$ID && echo "READY $ID pushed to fork ready/$ID (cloud PR)" \
  || echo "WARN fork push failed: the PC watcher submits $ID" )
}
# Rule: submitting a proof has top priority. By default (EARLY=1) it pushes right after the cheap guards,
# before the official checker; the checker then runs and any failure is fixed afterwards (worker/fixready.sh puts the fix into the same PR; EARLY=0 = check first).
[ "${EARLY:-1}" = 1 ] && [ "${NOPUSH:-0}" != 1 ] && push_ready "guards passed, checker pending"
[ "${EARLY:-1}" = 1 ] && [ "${NOPUSH:-0}" != 1 ] && [ "${NOCHECK:-0}" = 1 ] && { echo "pushed; NOCHECK=1, official checker skipped"; exit 0; }
# Check policy (2026-11-25 14:27): the official checker only for certificates over ~300 KB (CHECK=1 forces it).
[ "${EARLY:-1}" = 1 ] && [ "${NOPUSH:-0}" != 1 ] && [ "${CHECK:-0}" != 1 ] && [ $(stat -c %s "$F") -lt 307200 ] && { echo "pushed; file under 300 KB, official checker skipped (CHECK=1 to force)"; exit 0; }
( cd $T && timeout 1500 node tools/check-lean.mjs $REL $W/statement.txt "$(tr -d '\n' < $W/gap.kind)" > $W/check.out 2> $W/check.err ) || true
tail -1 $W/check.out | grep -q '^ACCEPTED' || { tail -3 $W/check.out; grep -m3 -i 'fault\|error' $W/check.err; echo "FAIL checker"; exit 1; }
echo "checker: $(tail -1 $W/check.out | cut -c1-100)"
[ "${NOPUSH:-0}" = 1 ] && { echo "CHECKED $ID (no push)"; exit 0; }
[ "${NOPUSH:-0}" = 1 ] || [ "${EARLY:-1}" = 1 ] || push_ready "official checker ACCEPTED"
