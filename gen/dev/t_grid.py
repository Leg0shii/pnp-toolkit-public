# exploratory search on another grid (no Lean): python3 dev/t_grid.py   -> L-meta-4819 without its side constraints
import sys, time
sys.path.insert(0, '/home/pnp/pnp-toolkit/gen')
from pnpgen import rule as cm, inst, search
rows = 29
base_s = [330021798, 206849113, 268469123, 9466894, 6719660, 277352752, 16849344, 101588480, 403693568, 535822336]
target = 123822719
n = int(sys.argv[1]) if len(sys.argv) > 1 else 14
E = [r for r in range(rows) if (target >> r) & 1]
N = [r for r in range(rows) if not (target >> r) & 1]
print('grid', len(E), 'x', len(N))
ps = E + N
inv = [0] * rows
for i, r in enumerate(ps): inv[r] = i
cm.set_grid(len(E), len(N))
I = inst.Inst()
I.n = n
I.base10 = sorted(inst.apply_rowperm(inv, w) for w in base_s)
I.ONES = (1 << rows) - 1
I.base12 = [0, I.ONES] + I.base10
I.TARGET = (1 << len(E)) - 1
I.dsw = [[(0, 1)]]
S = search.Search(I)
t = time.time()
try:
    L = S.table()
    print('CLOSED: states', sum(len(v) for v in L.values()), [len(L[k]) for k in range(n, 0, -1)], 'roots', S.roots, '%.0fs' % (time.time() - t))
except SystemExit as e:
    print('RESULT', e)
