#!/usr/bin/env python3
# inst_ab.py : instantiate the grid-parametrised Lean templates pre_ab.lean / rpart_ab.lean / bridge_ab.lean for a
# grid of A one-rows x B zero-rows of the target (canonical layout: bits 0..A-1 = rows where the target is 1, bits
# A..A+B-1 = rows where it is 0; cell (e, i) = bit B*e + i of an (A*B)-bit number).
#
#   python3 grid/inst_ab.py A B OUTDIR     writes OUTDIR/{pre,rpart,bridge}.lean (grid placeholders substituted, the
#                                          generator's own placeholders @@NS@@, @@BASE10@@, ... are left in place)
#   python3 grid/inst_ab.py --check        regression: A = B = 12 reproduces gen/lean/{pre,rpart,bridge}.lean
#
# Limits: A <= 16 (colsOf / hullC OR 16 fields by doubling), 2 <= B <= 16 (rowsOf ORs the B bits of a field with 4
# shifts whose subset sums are exactly 0 .. B-1).
import os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
NAMES = ('pre', 'rpart', 'bridge')
GRID_KEYS = ('A', 'B', 'AB', 'R', 'TG', 'BM', 'NM', 'ONES', 'POW', 'B2', 'B4', 'B8', 'F1', 'F2', 'F3', 'F4',
             'FULL', 'ROWM', 'TBCOL', 'TBCOLDEF')


def field_shifts(b):
    """4 shifts s with {subset sums} = {0, .., b-1}: halve the remaining span, round up"""
    n = b - 1
    out = []
    for _ in range(4):
        s = (n + 1) // 2
        out.append(s)
        n -= s
    assert n == 0, 'B = %d needs more than 4 shifts (B <= 16)' % b
    sums = {0}
    for s in out:
        sums |= {x + s for x in sums}
    assert sums == set(range(b)), (b, out)
    return out


def values(a, b):
    assert 1 <= a <= 16, 'A <= 16: the hull code ORs at most 16 fields'
    assert 2 <= b <= 16, '2 <= B <= 16'
    r = a + b
    f = field_shifts(b)
    v = dict(A=a, B=b, AB=a * b, R=r, TG=(1 << a) - 1, BM=(1 << b) - 1, NM=((1 << b) - 1) << a,
             ONES=(1 << r) - 1, POW=1 << r, B2=2 * b, B4=4 * b, B8=8 * b,
             F1=f[0], F2=f[1], F3=f[2], F4=f[3],
             FULL=(1 << (a * b)) - 1, ROWM=sum(1 << (b * e) for e in range(a)))
    if a == b:
        # 2^A - 1 = 2^B - 1: the testBit lemma of the target word serves for the column mask as well
        v['TBCOL'] = 'tb4095'
        v['TBCOLDEF'] = ''
    else:
        v['TBCOL'] = 'tbcol'
        v['TBCOLDEF'] = ('theorem tbcol (i : ℕ) : (%d : ℕ).testBit i = decide (i < %d) := by\n'
                         '  have e : (%d : ℕ) = 2 ^ %d - 1 := by norm_num\n'
                         '  rw [e, Nat.testBit_two_pow_sub_one]\n\n' % (v['BM'], b, v['BM'], b))
    return v


# placeholders of the generator itself that share a name with a grid placeholder and are therefore NOT substituted
# here: in bridge.lean @@ONES@@ is emit.bridge's all-ones word WITH its type, `(16777215 : BitVec 24)`
KEEP = {'bridge': ('ONES',)}


def template(name):
    return open(os.path.join(HERE, name + '_ab.lean'), encoding='utf-8').read()


def instantiate(name, a, b):
    """template text with the grid placeholders replaced; other placeholders stay"""
    text = template(name)
    keep = KEEP.get(name, ())
    for k, x in values(a, b).items():
        if k not in keep:
            text = text.replace('@@' + k + '@@', str(x))
    left = (set(re.findall(r'@@(\w+)@@', text)) & set(GRID_KEYS)) - set(keep)
    assert not left, left
    return text


def check():
    src = os.path.join(os.path.dirname(HERE), 'lean')
    ok = True
    for n in NAMES:
        want = open(os.path.join(src, n + '.lean'), encoding='utf-8').read()
        got = instantiate(n, 12, 12)
        same = want == got
        ok &= same
        print('%-7s 12 x 12: %s (%d bytes)' % (n, 'IDENTICAL' if same else 'DIFFERENT', len(got.encode())))
    return ok


def main():
    if sys.argv[1:] == ['--check']:
        sys.exit(0 if check() else 1)
    a, b, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    os.makedirs(out, exist_ok=True)
    for n in NAMES:
        open(os.path.join(out, n + '.lean'), 'w', encoding='utf-8').write(instantiate(n, a, b))
    print('grid %d x %d -> %s' % (a, b, out), values(a, b))


if __name__ == '__main__':
    main()
