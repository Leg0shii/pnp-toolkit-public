#!/bin/bash
# pushstep.sh <step-id> <file.lean> "<one-line PR description>"
# Submit ONE proof file that already passed testrun.sh. Does NOT touch the checker tree.
# Refuses if the step is no longer posted or a blocking direct PR exists (open or merged L_ file).
set -e
ID=$1; F=$(readlink -f "$2"); DESC=$3; MOD=$(echo "$ID" | tr - _)
REPO=/home/pnp/pequalnp-proofs; TK=/home/pnp/pnp-toolkit
python3 -I - "$ID" <<'PY'
import json,sys,urllib.request
g=json.load(urllib.request.urlopen(urllib.request.Request("https://data.pequalnp.com/data/desk/gaps.json",headers={"User-Agent":"pnp-toolkit"}),timeout=120))["gaps"]
sys.exit(0 if any(x.get("id")==sys.argv[1] for x in g) else "step no longer posted: "+sys.argv[1])
PY
B=$(python3 -I $TK/survey/survey.py check "$ID" | python3 -I -c "import json,sys; print(len(json.load(sys.stdin)['blocking_direct_prs']))")
[ "$B" = "0" ] || { echo "REFUSED: blocking direct PR exists for $ID"; exit 1; }
SZ=$(wc -c < "$F"); [ "$SZ" -le 524288 ] || { echo "REFUSED: size $SZ"; exit 1; }
cd $REPO && git fetch -q upstream && git checkout -q -B "$ID" upstream/main
cp "$F" lean/PEqualNP/Outside/$MOD.lean && git add lean/PEqualNP/Outside/$MOD.lean
[ "$(git diff --cached --name-only)" = "lean/PEqualNP/Outside/$MOD.lean" ] || { echo "REFUSED: unexpected staged files"; exit 1; }
git -c user.name=Leg0shii -c user.email=46093332+Leg0shii@users.noreply.github.com commit -qm "$ID

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>"
git push -q -f -u origin "$ID" 2>&1 | grep -v "^remote:" || true
U=$(gh pr create --repo open-goat/pequalnp-proofs --head "Leg0shii:$ID" --title "$ID" --body "$DESC

🤖 Generated with [Claude Code](https://claude.com/claude-code)" 2>&1 | grep -E "^https")
echo "$U"
echo "$(date '+%F %T') $ID submitted (testrun PASS) $U" >> /home/pnp/pnp-desk/status.log
