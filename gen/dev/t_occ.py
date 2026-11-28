import sys, pickle, collections
sys.path.insert(0, '/home/pnp/pnp-toolkit/gen')
from pnpgen import inst, search
for step in sys.argv[1:]:
    I = inst.load('config/%s.json' % step)
    S = search.Search(I, log=open('/dev/null', 'w'))
    S.table(); S.plan()
    tot = sum(len(v) for v in S.Rall.values())
    occs = collections.Counter(o for k in S.OCC for o in S.OCC[k].values())
    print(step, 'group', len(I.group), I.dsw if len(I.dsw) < 2 else '', 'R entries', tot, 'occ histogram', sorted(occs.items())[:8])
    for mb in (None, 200000, 100000, 50000, 0):
        for mo in (1, 2):
            S.select(mb, mo)
            t, r = S.total_cost()
            print('   max_bytes', mb, 'min_occ', mo, 'entries', sum(len(v) for v in S.R.values()), 'bytes', S.Rbytes, 'units T %.0f R %.0f total %.0f' % (t, r, t + r))
