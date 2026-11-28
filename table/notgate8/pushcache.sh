#!/usr/bin/env bash
# Copy new 8-vertex pre-solves (team/notgate/presolved8/*.json.gz, gen8's canonical key) into the toolkit's
# cache/notgate8/ on a cache-ng8-<time> branch (the PC auto-merges cache-* branches; nglookup serves them).
#   bash table/notgate8/pushcache.sh [SRC]     (default /mnt/project-files/team/notgate/presolved8)
set -euo pipefail
TK="$(cd "$(dirname "$0")/../.." && pwd)"
SRC="${1:-/mnt/project-files/team/notgate/presolved8}"
git -C "$TK" fetch -q origin main
WT=$(mktemp -d); trap 'git -C "$TK" worktree remove --force "$WT" >/dev/null 2>&1 || true' EXIT
git -C "$TK" worktree add -q --detach "$WT" origin/main
mkdir -p "$WT/cache/notgate8"
n=0
for f in "$SRC"/*.json.gz; do
  [ -e "$f" ] || continue
  b=$(basename "$f")
  [ -e "$WT/cache/notgate8/$b" ] && continue
  gzip -t "$f" 2>/dev/null || continue           # skip a file still being written
  cp "$f" "$WT/cache/notgate8/$b"; n=$((n + 1))
done
[ "$n" -eq 0 ] && { echo "nothing new"; exit 0; }
git -C "$WT" add cache/notgate8
git -C "$WT" -c user.name=Leg0shii -c user.email=46093332+Leg0shii@users.noreply.github.com \
  commit -q -m "cache/notgate8: $n pre-solved 8-vertex graphs"
B="cache-ng8-$(date -u +%H%M%S)"
for i in 1 2 3 4; do git -C "$WT" push -q origin "HEAD:refs/heads/$B" && break; sleep $((i * 5)); done
echo "pushed $B ($n files)"
