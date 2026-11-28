#!/usr/bin/env python3
# gen.py <config.json> <out.lean> [--tb N] [--rb N] [--max-bytes N] [--min-occ N] [--no-cert] [--dev-bridge]
#        [--statement FILE] [--gaps FILE]
# Generic generator of word-trace lower-bound proofs (see NOTES.md).  The desk statement is taken from
# --statement (exact bytes), else from the config key statement.text, else from the gaps.json snapshot.
import sys, os, json, argparse, pickle, hashlib, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from pnpgen import inst, search, emit


def statement_of(I, args):
    if args.statement:
        return open(args.statement, encoding='utf-8').read()
    t = I.cfg['statement'].get('text')
    if t:
        return t
    g = json.load(open(args.gaps, encoding='utf-8'))
    for r in g['gaps']:
        if r['id'] == I.step:
            return r['statement']
    raise SystemExit('statement of %s not found in %s' % (I.step, args.gaps))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('config')
    ap.add_argument('out')
    ap.add_argument('--tb', type=float, default=8000)
    ap.add_argument('--rb', type=float, default=4000)
    ap.add_argument('--max-bytes', type=int, default=500000, help='file size target (hard limit of the desk: 524288)')
    ap.add_argument('--min-occ', type=int, default=2, help='R list entry only for refuted children met this often')
    ap.add_argument('--state-cap', type=float, default=9000, help='largest kernel cost of one table state (memory spike)')
    ap.add_argument('--dev-bridge', action='store_true')
    ap.add_argument('--no-cert', action='store_true', help='dev: soundness part + bridge, certificate replaced by sorry')
    ap.add_argument('--statement')
    ap.add_argument('--gaps', default=os.path.join(HERE, 'data', 'gaps.json'))
    args = ap.parse_args()
    I = inst.load(args.config)
    stmt = statement_of(I, args)
    if args.dev_bridge:
        body = emit.dev_bridge(I, stmt)
        open(args.out, 'w', encoding='utf-8').write(body)
        return
    S = search.Search(I)
    key = hashlib.sha256(json.dumps([I.base10, I.n, I.dsw], sort_keys=True).encode()).hexdigest()[:16]
    cdir = os.path.join(HERE, 'cache', I.step)
    os.makedirs(cdir, exist_ok=True)
    cf = os.path.join(cdir, 'search-%s.pkl' % key)
    if os.path.exists(cf):
        d = pickle.load(open(cf, 'rb'))
        S.layers, S.Rall, S.OCC, S.NC, S.roots, S.kids = d['layers'], d['R'], d['OCC'], d['NC'], d['roots'], d['kids']
    else:
        t0 = time.time()
        S.table()
        S.plan()
        pickle.dump(dict(layers=S.layers, R=S.Rall, OCC=S.OCC, NC=S.NC, roots=S.roots, kids=S.kids), open(cf, 'wb'))
        with open(os.path.join(cdir, 'table.txt'), 'w') as f:
            for k in range(I.n, 0, -1):
                for l in sorted(S.layers[k]):
                    f.write('%d %d %s\n' % (k, len(l), ' '.join(map(str, l))))
        print('search %.0fs' % (time.time() - t0), file=sys.stderr)
    # R lists: entries met at least --min-occ times, then cut by saving per byte until the file fits --max-bytes
    rb = None
    cap = args.state_cap
    while True:
        S.select(rb, args.min_occ, cap)
        body, nch = emit.full(I, S, stmt, args.tb, args.rb, nocert=args.no_cert)
        nb = len(body.encode())
        if nb <= args.max_bytes or S.Rbytes == 0:
            break
        if S.Rbytes <= S.Rforced:
            cap *= 1.25                 # the cap alone does not fit: allow heavier states
            rb = None
            continue
        rb = max(S.Rforced, S.Rbytes - (nb - args.max_bytes) - 2000)
    open(args.out, 'w', encoding='utf-8').write(body)
    tu, ru = S.total_cost()
    states = sum(len(v) for v in S.layers.values())
    print('step', I.step, 'states', states, 'per level', [len(S.layers[k]) for k in range(I.n, 0, -1)],
          'roots', S.roots, 'refuted children K>=2', sum(len(v) for v in S.Rall.values()),
          'in R lists', sum(len(v) for v in S.R.values()),
          'group order', I.order, 'chunks', nch, 'bytes', nb,
          'kernel units %.2fM (about %.0f s per pass here)' % ((tu + ru) / 1e6, (tu + ru) * 1.0e-4),
          'heaviest state %.0f units' % S.max_state_cost(), file=sys.stderr)
    if nb > 524288:
        print('WARNING: file larger than 524,288 bytes', file=sys.stderr)


if __name__ == '__main__':
    main()
