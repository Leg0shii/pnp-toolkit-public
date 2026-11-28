import sys, time, pickle
sys.path.insert(0, '/home/pnp/pnp-toolkit/gen')
from pnpgen import inst, search
I = inst.load(sys.argv[1])
S = search.Search(I)
t = time.time()
L = S.table()
print('table', sum(len(v) for v in L.values()), [len(L[k]) for k in range(I.n, 0, -1)], 'roots', S.roots, 'kids', S.kids, time.time() - t)
R = S.plan()
print('R', {k: (len(v), sum(v.values())) for k, v in R.items()}, time.time() - t)
ref = set()
if len(sys.argv) > 2:
    for line in open(sys.argv[2]):
        f = list(map(int, line.split()))
        if f: ref.add((f[0], tuple(f[2:])))
    mine = set((k, s) for k in L for s in L[k])
    print('table identical to reference:', mine == ref)
if len(sys.argv) > 3:
    R0 = pickle.load(open(sys.argv[3], 'rb'))
    print('R identical to reference:', R0 == R)
