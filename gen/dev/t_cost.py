import sys, pickle, os, json, hashlib
sys.path.insert(0, '/home/pnp/pnp-toolkit/gen')
from pnpgen import inst, search
for step in sys.argv[1:]:
    I = inst.load('config/%s.json' % step)
    S = search.Search(I, log=open('/dev/null', 'w'))
    key = hashlib.sha256(json.dumps([I.base10, I.n, I.dsw], sort_keys=True).encode()).hexdigest()[:16]
    d = pickle.load(open('cache/%s/search-%s.pkl' % (step, key), 'rb'))
    S.layers, S.Rall, S.OCC, S.NC = d['layers'], d['R'], d['OCC'], d['NC']
    for mo in (1, 2):
        S.select(None, mo)
        cs = sorted((S.scost(l, k - 1) for k in S.layers if k >= 1 for l in S.layers[k]), reverse=True)
        rs = sorted((nn + 20 for rk in S.R.values() for nn in rk.values()), reverse=True)
        print(step, 'min_occ', mo, 'states', len(cs), 'top state costs', [int(c) for c in cs[:8]], 'sum', int(sum(cs)),
              '| top R costs', rs[:5])
