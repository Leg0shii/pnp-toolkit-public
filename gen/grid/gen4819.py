#!/usr/bin/env python3
# gen4819.py : test files for the 16 x 13 grid (L-meta-4819: 29 rows, base = 9 inputs + NOT x_0, target 123822719,
# 14 steps, WITHOUT the statement's side constraints, no symmetry).  The instance is built by hand as in
# gen/dev/t_grid.py; the statement glue is not generated (the file ends after the bridge theorems).
#
#   python3 grid/gen4819.py nocert build/sound_4819.lean     soundness part + stub certificate + bridge (10 s build)
#   python3 grid/gen4819.py full   build/full_4819.lean      soundness part + real certificate chunks + bridge
#   options: --tb 8000 --rb 4000 --min-occ 2 --state-cap 9000 --n 14
import sys, os, argparse, time, pickle
GRID = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, GRID)
from pnpgen import rule as cm, inst, search, emit

ROWS = 29
BASE_S = [330021798, 206849113, 268469123, 9466894, 6719660, 277352752, 16849344, 101588480, 403693568, 535822336]
TARGET_S = 123822719


def instance(n):
    I = inst.Inst()
    I.step = 'L-meta-4819'
    I.ns = 'PEqualNP.Outside.L_meta_4819'
    I.cfg = {'statement': {'shape': 'none'}}
    I.rows = ROWS
    E = [r for r in range(ROWS) if (TARGET_S >> r) & 1]
    N = [r for r in range(ROWS) if not (TARGET_S >> r) & 1]
    I.A, I.B = len(E), len(N)
    cm.set_grid(I.A, I.B)
    I.ps = E + N
    inv = [0] * ROWS
    for i, r in enumerate(I.ps):
        inv[r] = i
    I.n = n
    I.ONES = (1 << ROWS) - 1
    I.TARGET = (1 << I.A) - 1
    assert inst.apply_rowperm(inv, TARGET_S) == I.TARGET
    I.base_s = list(BASE_S)
    I.target_s = TARGET_S
    I.base10 = sorted(inst.apply_rowperm(inv, w) for w in BASE_S)
    I.base12 = [0, I.ONES] + I.base10
    I.dsw = [[(0, 1)]]              # no symmetry: one identity network
    I.order = 1
    return I


def assemble(I, cert):
    """emit.full without the statement glue: imports + pre + rpart + certificate + bridge + end"""
    st = emit.sig_text(I)
    body = emit.sub(emit.rd_ab('pre', I), IMPORTS=emit.imports(I, ''), NS=I.ns, BASE10=emit.nat_list(I.base10),
                    SIGDEFS=st['SIGDEFS'], SIGPROOFS=st['SIGPROOFS'], SYMHAS=st['SYMHAS'])
    body += emit.sub(emit.rd_ab('rpart', I), CANONDEF=st['CANONDEF'], CANONREACH=st['CANONREACH'])
    body += '\n'
    body += cert
    kw = dict(N=I.n, ROWS=I.rows, PS=emit.nat_list(I.ps), TARGETS='(%d : BitVec %d)' % (I.target_s, I.rows),
              BASEW=emit.bitvec_list(I.base_s, I.rows), ONES='(%d : BitVec %d)' % (I.ONES, I.rows))
    body += emit.sub(emit.rd_ab('bridge', I), **kw) + '\n'
    body += 'end %s\n' % I.ns
    return body


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('mode', choices=['nocert', 'full'])
    ap.add_argument('out')
    ap.add_argument('--n', type=int, default=14)
    ap.add_argument('--tb', type=float, default=8000)
    ap.add_argument('--rb', type=float, default=4000)
    ap.add_argument('--min-occ', type=int, default=2)
    ap.add_argument('--state-cap', type=float, default=9000)
    args = ap.parse_args()
    I = instance(args.n)
    print('grid', I.A, 'x', I.B, 'base10', I.base10, file=sys.stderr)
    if args.mode == 'nocert':
        cert = ('theorem noStart : NoStart false %d := sorry\n\n'
                'theorem noStartH : NoStartH false %d := noStart.toH\n\n' % (I.n, I.n))
        body = assemble(I, cert)
        nch = 0
    else:
        S = search.Search(I)
        t0 = time.time()
        S.table()
        S.plan()
        S.select(None, args.min_occ, args.state_cap)
        cert, nch = emit.certificate(S, args.tb, args.rb)
        body = assemble(I, cert)
        tu, ru = S.total_cost()
        print('states', sum(len(v) for v in S.layers.values()), 'per level', [len(S.layers[k]) for k in range(I.n, 0, -1)],
              'roots', S.roots, 'refuted children K>=2', sum(len(v) for v in S.Rall.values()),
              'in R lists', sum(len(v) for v in S.R.values()), 'chunks', nch,
              'kernel units %.2fM (about %.0f s per pass)' % ((tu + ru) / 1e6, (tu + ru) * 1.0e-4),
              'heaviest state %.0f units' % S.max_state_cost(), 'search %.0fs' % (time.time() - t0), file=sys.stderr)
    open(args.out, 'w', encoding='utf-8').write(body)
    print('wrote', args.out, len(body.encode()), 'bytes', 'chunks', nch, file=sys.stderr)


if __name__ == '__main__':
    main()
