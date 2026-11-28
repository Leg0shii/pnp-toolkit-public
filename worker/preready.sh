#!/bin/bash
# preready.sh <key> <file.lean>
# The file proves one hypothesis of an open reduction PR ahead of posting. It must end with ONE
# theorem `theorem PEqualNP.Outside.Pre :` + the statement exactly as in pre/index.json + `:= by ...`,
# helpers above it in `namespace PEqualNP.Outside.Pre_<key with _>` ... `end` at column 0, no `#`
# commands, no double quotes, no native_decide, no sorry. Compiles it, checks axioms, then pushes
# branch preproof/<key> with preproof/<key>.lean. The PC watcher fires it when the step is posted.
# Policy: a step that is NOT posted yet gets the FULL official checker now
# (tools/check-lean.mjs, under a stand-in name L_meta_99999 and the statement with the file's own
# `open` lines as a term-level `open .. in`). At posting time the watcher only runs the fast gate
# (rfl match + compile + format), opens the PR at once, and a later CI failure is fixed in the same PR.
# PREREADY_FULL=0 skips the full check (not recommended).
set -e
export PATH=/opt/lean/lean-4.36.0-linux/bin:$PATH
KEY=$1; F=$(readlink -f "$2")
TK=$(dirname "$(dirname "$(readlink -f "$0")")")
T=${PNP_TREE:-/home/user/pequalnp-proofs}
grep -q '^theorem PEqualNP.Outside.Pre' "$F" || { echo "FAIL: last theorem must be named PEqualNP.Outside.Pre"; exit 1; }
grep -nE 'sorry|native_decide|^#|"' "$F" && { echo "FAIL: forbidden token above"; exit 1; }
W=$(mktemp -d); trap 'rm -rf $W' EXIT
cp "$F" $W/T.lean; printf '\n#print axioms PEqualNP.Outside.Pre\n' >> $W/T.lean
( cd $T/lean && timeout 1200 lake env lean $W/T.lean ) > $W/out 2>&1 || { tail -20 $W/out; echo "FAIL: does not compile"; exit 1; }
grep -q 'error' $W/out && { grep -m5 error $W/out; echo "FAIL"; exit 1; }
grep -qE "does not depend on any axioms|depends on axioms: \[(propext|Classical.choice|Quot.sound|, )*\]" $W/out || { grep axioms $W/out; echo "FAIL: axioms"; exit 1; }
CHK="full check skipped"
if [ "${PREREADY_FULL:-1}" = 1 ]; then
  export PEQUALNP_REAL_LAKE=${PEQUALNP_REAL_LAKE:-/opt/lean/lean-4.36.0-linux/bin/lake}
  [ -x "$HOME/.elan/bin/lake" ] && unset PEQUALNP_REAL_LAKE
  REL=lean/PEqualNP/Outside/L_meta_99999.lean
  [ -e "$T/$REL" ] && { echo "FAIL: $REL busy (another preready running?)"; exit 1; }
  trap 'rm -rf $W; rm -f "$T/$REL"' EXIT
  python3 -I - "$F" "$T/$REL" $W/stmt.txt <<'PY'
import re, sys
src = open(sys.argv[1]).read()
m = list(re.finditer(r"^theorem PEqualNP\.Outside\.Pre\s*:", src, re.M))[-1]
k = src.find(":= by", m.end())
opens = " ".join(l[5:].strip() for l in src[:m.start()].split("\n") if l.startswith("open ") and not l.rstrip().endswith(" in"))
open(sys.argv[3], "w").write((f"open {opens} in\n" if opens else "") + src[m.end():k].strip("\n").rstrip())
open(sys.argv[2], "w").write(src[:m.start()] + "theorem PEqualNP.Outside.L_meta_99999 :" + src[m.end():])
PY
  T0=$(date +%s)
  ( cd $T && timeout 1500 node tools/check-lean.mjs $REL $W/stmt.txt check > $W/ck.out 2> $W/ck.err ) || true
  DT=$(( $(date +%s) - T0 ))
  tail -1 $W/ck.out | grep -q '^ACCEPTED' || { tail -2 $W/ck.out; grep -m3 -i 'fault\|error' $W/ck.err; echo "FAIL: official checker (${DT}s)"; exit 1; }
  [ $DT -gt 900 ] && echo "WARN: official check took ${DT}s here; CI allows 1200 s on slower cores"
  CHK="official checker ACCEPTED in ${DT}s"
  rm -f "$T/$REL"
fi
cd $TK
mkdir -p $W/r/preproof && cp "$F" $W/r/preproof/$KEY.lean
BLOB=$(git hash-object -w $W/r/preproof/$KEY.lean)
SUB=$(printf '100644 blob %s\t%s.lean\n' $BLOB $KEY | git mktree)
TREE=$(printf '040000 tree %s\tpreproof\n' $SUB | git mktree)
C=$(git -c user.name=Leg0shii -c user.email=46093332+Leg0shii@users.noreply.github.com commit-tree $TREE -m "preproof $KEY ($CHK)")
git push -q -f origin $C:refs/heads/preproof/$KEY
echo "PREPROOF $KEY pushed (compiles, axioms ok, $CHK)"
