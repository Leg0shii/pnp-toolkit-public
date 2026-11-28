#!/bin/bash
# setup-cloud.sh: Lean 4.36 + Mathlib cache + PEqualNP.Defs in a cloud session (~3 min). Idempotent.
set -e
T=${PNP_TREE:-/home/user/pequalnp-proofs}
if [ ! -x /opt/lean/lean-4.36.0-linux/bin/lean ]; then
  python3 -c 'import zstandard' 2>/dev/null || pip install -q zstandard
  mkdir -p /opt/lean && cd /opt/lean
  curl -sSL https://releases.lean-lang.org/lean4/v4.36.0/lean-4.36.0-linux.tar.zst -o l.tar.zst
  python3 -c "import zstandard,tarfile; tarfile.open(fileobj=zstandard.ZstdDecompressor().stream_reader(open('l.tar.zst','rb')),mode='r|').extractall('.')"
fi
export PATH=/opt/lean/lean-4.36.0-linux/bin:$PATH
[ -d $T/.git ] || git clone -q --depth 1 https://github.com/open-goat/pequalnp-proofs $T 2>/dev/null || { mkdir -p $T; git -C $T init -q; }
cd $T
git fetch -q --depth 1 https://github.com/open-goat/pequalnp-proofs main && git checkout -q -f -B up FETCH_HEAD
cd lean && lake exe cache get > /dev/null && lake build PEqualNP.Defs 2>&1 | tail -1
echo "OK. Use: export PATH=/opt/lean/lean-4.36.0-linux/bin:\$PATH; cd $T/lean; lake env lean <file>"
