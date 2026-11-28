"""Build 'not RepSizeAtMost (5-by-5 mask) 10' from the accepted live-set proof L-meta-9181 (merged, Apache-2.0;
its live-set notions follow L-meta-1449). Covers every mask, including those with more than 16 zero-points that
the tb-16 template (gen_rep55_neg.py) refuses. Only the data changes: 128 (one-point, zero-point) pairs
(all pairs sharing a row or a column first, then the others, every cell used), the vertex words, the cell lists, the mask.
The proof is right for any pair list that uses every cell (the circuit must then be right on all 25 points);
the pairs only steer the pruning. gen_rep55_live.py <template.lean> <template suffix> <mask> <new suffix>"""
import sys, re
tp, old, mask, new = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
s = open(tp).read()
A = lambda u, v: (mask >> (5 * u + v)) & 1
P = [(u, v) for u in range(5) for v in range(5) if A(u, v)]
Z = [(u, v) for u in range(5) for v in range(5) if not A(u, v)]
assert P and Z, "empty or full graph"
near = [(p, q) for p in P for q in Z if p[0] == q[0] or p[1] == q[1]]
far = [(p, q) for p in P for q in Z if not (p[0] == q[0] or p[1] == q[1])]
pairs = list(near)
if len(pairs) > 128:
    pairs = pairs[:128]
used = {c for pq in pairs for c in pq}
for pq in far:                       # cover the cells still unused first
    if len(pairs) >= 128: break
    if pq[0] not in used or pq[1] not in used:
        pairs.append(pq); used |= set(pq)
for pq in far:
    if len(pairs) >= 128: break
    if pq not in pairs: pairs.append(pq)
i = 0
while len(pairs) < 128:              # few pairs: repeat
    pairs.append(pairs[i]); i += 1
assert {c for pq in pairs for c in pq} == set(P) | set(Z), "pair list must use every cell"
pairs.sort()
cells = [p for p, _ in pairs] + [q for _, q in pairs]
cu = [u for u, _ in cells]; cv = [v for _, v in cells]
words = []
for w in range(10):
    x = 0
    for k, (u, v) in enumerate(cells):
        if (w < 5 and u == w) or (w >= 5 and v == w - 5): x |= 1 << k
    words.append("0x%064x" % x)
oldmask = re.search(r"^def graph .*\((\d+) : ℕ\)", s, re.M).group(1)
s = re.sub(r"^def inputs : List W := \[.*\]$", "def inputs : List W := [" + ", ".join(words) + "]", s, flags=re.M)
s = re.sub(r"^def cellU : List ℕ := \[.*\]$", "def cellU : List ℕ := " + str(cu), s, flags=re.M)
s = re.sub(r"^def cellV : List ℕ := \[.*\]$", "def cellV : List ℕ := " + str(cv), s, flags=re.M)
s = s.replace(f"({oldmask} : ℕ).testBit", f"({mask} : ℕ).testBit")
s = re.sub(r"PEqualNP\.Outside\." + old + r"(?![0-9A-Za-z_])", "PEqualNP.Outside." + new, s)
s = s.replace(f"namespace PEqualNP.Outside.{new}\n",
              f"namespace PEqualNP.Outside.{new}\n\n-- Adapted from the merged L_meta_9181 of this repository (Apache-2.0) with the data of this graph.\n", 1)
assert str(oldmask) not in s or mask == int(oldmask)
sys.stdout.write(s)
