#!/usr/bin/env python3
# mk_ab.py : derive the (A, B)-parametrised templates pre_ab.lean / rpart_ab.lean / bridge_ab.lean from the 12 x 12
# templates gen/lean/{pre,rpart,bridge}.lean.  Every grid constant is replaced by a placeholder according to its ROLE
# (decided from the local context of the occurrence), then the proof patches in PATCHES are applied.
# A review listing (old line / new line) goes to review.txt.     usage: python3 grid/mk_ab.py
import os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(os.path.dirname(HERE), 'lean')

UNAMBIG = {'144': 'AB', '16777215': 'ONES', '16777216': 'POW', '16773120': 'NM', '96': 'B8', '48': 'B4'}
NUM = re.compile(r'(?<![\w@.])(12|24|48|96|144|4095|16773120|16777215|16777216)(?![\w@.])')


def role12(left, right, line):
    if re.search(r"\be'? < $", left):
        return 'A'                                  # e < 12, e' < 12
    if re.match(r" ≤ i\b", right):
        return 'A'                                  # 12 ≤ i, 12 ≤ i'
    if right.startswith(' + '):
        return 'A'                                  # 12 + q % 12, 12 + i
    if left.endswith('>>> ') or left.endswith('Nat.shiftRight x '):
        return 'A'                                  # x >>> 12
    if left.endswith('p i < ') or left.endswith('↔ i < '):
        return 'A'                                  # BitPerm
    if left.endswith('i + d < '):
        return 'A'                                  # dsw_perm
    if left.endswith('rect_tb _ _ _ _ '):
        return 'A'
    if line.startswith('theorem tb4095') or left.endswith('(@@TG@@ : ℕ) = 2 ^ '):
        return 'A'                                  # 4095 = 2 ^ 12 - 1
    if re.search(r'\) @@BM@@\) $', left) and right.strip() == '':
        return 'A'                                  # rectW: rect x (.. 4095) 12
    return 'B'


def role24(left, right, line):
    if left.endswith('@@B4@@) '):
        return 'B2'                                 # hull shifts .. 48) 24) 12)
    return 'R'


def role4095(left, right, line):
    if 'Nat.xor (Nat.shiftRight x ' in left or left.endswith('^^^ '):
        if 'show ((x >>> ' in left or 'Nat.xor (Nat.shiftRight x ' in left:
            return 'BM'                             # rectW: complement of the zero-row part, B bits
    if line.startswith('def colsOf'):
        return 'BM'
    return 'TG'


def conv_line(line):
    out = ''
    pos = 0
    for m in NUM.finditer(line):
        out += line[pos:m.start()]
        tok = m.group(1)
        right = line[m.end():]
        if tok in UNAMBIG:
            r = UNAMBIG[tok]
        elif tok == '12':
            r = role12(out, right, line)
        elif tok == '24':
            r = role24(out, right, line)
        else:
            r = role4095(out, right, line)
        out += '@@' + r + '@@'
        pos = m.end()
    return out + line[pos:]


# (old, new, count) exact text patches applied AFTER the constant pass (count = expected number of occurrences)
PATCHES_PRE = [
    # rowsOf / hullC: the OR over the B bits of one field uses 4 shifts whose subset sums are 0 .. B-1
    ('def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM',
     'def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p @@F1@@) @@F2@@) @@F3@@) @@F4@@) rowM', 1),
    ('  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)',
     '  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) @@F1@@) @@F2@@) @@F3@@) @@F4@@)', 1),
    ('  have h1 := orS_ex 1 p _ 1 6 h0\n  have h2 := orS_ex 1 p _ _ 3 h1\n  have h3 := orS_ex 1 p _ _ 1 h2\n'
     '  have h4 := orS_ex 1 p _ _ 1 h3\n',
     '  have h1 := orS_ex 1 p _ 1 @@F1@@ h0\n  have h2 := orS_ex 1 p _ _ @@F2@@ h1\n'
     '  have h3 := orS_ex 1 p _ _ @@F3@@ h2\n  have h4 := orS_ex 1 p _ _ @@F4@@ h3\n', 1),
    ('  have r1 := orSL_ex 1 (rowsOf p) _ 1 6 r0\n  have r2 := orSL_ex 1 (rowsOf p) _ _ 3 r1\n'
     '  have r3 := orSL_ex 1 (rowsOf p) _ _ 1 r2\n  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3\n',
     '  have r1 := orSL_ex 1 (rowsOf p) _ 1 @@F1@@ r0\n  have r2 := orSL_ex 1 (rowsOf p) _ _ @@F2@@ r1\n'
     '  have r3 := orSL_ex 1 (rowsOf p) _ _ @@F3@@ r2\n  have r4 := orSL_ex 1 (rowsOf p) _ _ @@F4@@ r3\n', 1),
    # literals that depend on (A, B)
    ('def full : ℕ := 22300745198530623141535718272648361505980415', 'def full : ℕ := @@FULL@@', 1),
    ('def rowM : ℕ := 5445847423328601499764522166702896582657', 'def rowM : ℕ := @@ROWM@@', 1),
    # testBit lemma of the column mask 2^B - 1 (the same lemma as tb4095 when A = B)
    ('theorem Reach.sep {m : Bool}', '@@TBCOLDEF@@theorem Reach.sep {m : Bool}', 1),
    ('  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]',
     '  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, @@TBCOL@@]', 1),
    ('  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h',
     '  rw [tb_land, Bool.and_eq_true, @@TBCOL@@, decide_eq_true_eq] at h', 1),
]
PATCHES_PRE += [tuple(x) for x in eval(open(os.path.join(HERE, 'proof_patches.py'), encoding='utf-8').read())] \
    if os.path.exists(os.path.join(HERE, 'proof_patches.py')) else []


def convert(name, patches, review):
    src = open(os.path.join(SRC, name), encoding='utf-8').read()
    lines = src.split('\n')
    out = []
    for no, line in enumerate(lines, 1):
        new = conv_line(line)
        if new != line:
            review.append('%s:%d\n  - %s\n  + %s' % (name, no, line, new))
        out.append(new)
    text = '\n'.join(out)
    for old, new, cnt in patches:
        assert text.count(old) == cnt, (name, old, text.count(old))
        text = text.replace(old, new)
        review.append('%s PATCH x%d\n  - %s\n  + %s' % (name, cnt, old.replace('\n', '\n    '), new.replace('\n', '\n    ')))
    dst = os.path.join(HERE, name.replace('.lean', '_ab.lean'))
    open(dst, 'w', encoding='utf-8').write(text)
    return text


def main():
    review = []
    convert('pre.lean', PATCHES_PRE, review)
    convert('rpart.lean', [], review)
    convert('bridge.lean', [], review)
    open(os.path.join(HERE, 'review.txt'), 'w', encoding='utf-8').write('\n'.join(review) + '\n')
    print('review entries', len(review))


if __name__ == '__main__':
    main()
