"""Build the 'not RepSizeAtMost (5-by-5 mask) 10' proof from the accepted template (tb-16's L-meta-9195
proof, as merged; Apache-2.0). Only the mask MM, the one-points OO and the zero-points ZZ change.
gen_rep55_neg.py <template.lean> <template module suffix> <mask> <new module suffix e.g. L_meta_10137>"""
import sys, re
tp, old, mask, new = sys.argv[1], sys.argv[2], int(sys.argv[3]), sys.argv[4]
s = open(tp).read()
oldmask = re.search(r"^def MM : ℕ := (\d+)$", s, re.M).group(1)
one = [p for p in range(25) if (mask >> p) & 1]
zero = [p for p in range(25) if not (mask >> p) & 1]
assert len(zero) <= 16, "template needs at most 16 zero-points"
s = re.sub(r"^def MM : ℕ := \d+$", f"def MM : ℕ := {mask}", s, flags=re.M)
s = re.sub(r"^def OO : List ℕ := \[.*\]$", "def OO : List ℕ := [" + ", ".join(map(str, one)) + "]", s, flags=re.M)
s = re.sub(r"^def ZZ : List ℕ := \[.*\]$", "def ZZ : List ℕ := [" + ", ".join(map(str, zero)) + "]", s, flags=re.M)
s = s.replace(f"({oldmask} : ℕ).testBit", f"({mask} : ℕ).testBit")
s = re.sub(r"PEqualNP\.Outside\." + old + r"(?![0-9A-Za-z_])", "PEqualNP.Outside." + new, s)
# credit line (the template already carries the tb-16 credit; keep one line, naming the merged source)
s = re.sub(r"^-- This file is the proof of L-meta-9195 by tb-16.*\n(--.*\n)?",
           "-- This file is the proof of L-meta-9195 by tb-16 (same repository, Apache-2.0) with the mask, the list OO of its\n"
           "-- one-points and the list ZZ of its zero-points replaced; the argument is unchanged.\n", s, flags=re.M)
assert mask == int(oldmask) or str(oldmask) not in s
sys.stdout.write(s)
