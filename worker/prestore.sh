#!/usr/bin/env bash
# File finished proofs under PREDICTED (not yet posted) statements into the watcher's store, in one command.
#   bash worker/prestore.sh TAG step|value STMT_FILE LEAN_FILE      one proof
#   bash worker/prestore.sh TAG LIST.tsv                            many: lines "kind<TAB>stmt_file<TAB>lean_file"
# STMT_FILE holds the exact text the desk will post (gaps.json "statement" for a step, "template" with @@VALUE@@ for
# a value step); only whitespace is normalized, so a different spelling is a different key and never matches.
# LEAN_FILE is named after its module: L_meta_<any>.lean (step) or V_meta_<any>__k<K>.lean (value step).
# Pushes branch cache-pre-<TAG>-<time> (cache/store/<key>.json + .lean.xz); the PC auto-merges cache-* branches and
# the watcher's astore family submits the file seconds after the statement is posted.
set -euo pipefail
TK="$(cd "$(dirname "$0")/.." && pwd)"
TAG="$1"; shift
ABS=(); for a in "$@"; do if [ -e "$a" ]; then ABS+=("$(realpath "$a")"); else ABS+=("$a"); fi; done
if [ "${#ABS[@]}" -eq 1 ]; then   # list: make its paths absolute too
  L=$(mktemp); while IFS=$'\t' read -r k s f; do [ -n "$k" ] && printf '%s\t%s\t%s\n' "$k" "$(realpath "$s")" "$(realpath "$f")"; done < "${ABS[0]}" > "$L"; ABS=("$L")
fi
git -C "$TK" fetch -q origin main
WT=$(mktemp -d); trap 'git -C "$TK" worktree remove --force "$WT" >/dev/null 2>&1 || true' EXIT
git -C "$TK" worktree add -q --detach "$WT" origin/main
python3 "$TK/watch/store.py" predict "${ABS[@]}" "$WT/cache/store"
B="cache-pre-$TAG-$(date -u +%H%M%S)"
git -C "$WT" add cache/store
git -C "$WT" -c user.name=Leg0shii -c user.email=46093332+Leg0shii@users.noreply.github.com \
  commit -q -m "store: predicted proofs ($TAG)"
for i in 1 2 3 4; do git -C "$WT" push -q origin "HEAD:refs/heads/$B" && break; sleep $((i * 5)); done
echo "pushed $B"
