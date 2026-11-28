# exploratory: monotone circuit size of the edge function of a small graph (python only)
#   python3 dev/t_graph.py <nvertices> <k> <edges as a-b,c-d,...>
# rows = edges (function 1) and maximal independent sets (function 0); search for a trace of <= k AND/OR steps.
import sys, time, itertools
sys.path.insert(0, '/home/pnp/pnp-toolkit/gen')
from pnpgen import rule as cm, inst, search
nv = int(sys.argv[1]); k = int(sys.argv[2])
edges = [tuple(map(int, e.split('-'))) for e in sys.argv[3].split(',')]
adj = {v: set() for v in range(nv)}
for a, b in edges: adj[a].add(b); adj[b].add(a)
mis = []
for m in range(1 << nv):
    S = [v for v in range(nv) if (m >> v) & 1]
    if any(b in adj[a] for a in S for b in S): continue
    if all((m >> v) & 1 or any(u in adj[v] for u in S) for v in range(nv)): mis.append(m)
E = [(1 << a) | (1 << b) for a, b in edges]
print('edges', len(E), 'maximal independent sets', len(mis))
if len(E) > 16 or len(mis) > 16 or len(mis) < 2:
    raise SystemExit('grid too large for the Lean templates')
rows = E + mis
A, B = len(E), len(mis)
cm.set_grid(A, B)
I = inst.Inst(); I.n = k
I.base10 = sorted(sum(((r >> i) & 1) << j for j, r in enumerate(rows)) for i in range(nv))
assert len(set(I.base10)) == nv
I.ONES = (1 << (A + B)) - 1; I.base12 = [0, I.ONES] + I.base10; I.TARGET = (1 << A) - 1
I.dsw = [inst.dsw_layers(p, A + B) for p in sorted(inst.auto_sym(I.base10, A + B, A)) if p != tuple(range(A + B))] or [[(0, 1)]]
S = search.Search(I, log=open('/dev/null', 'w'))
t = time.time()
try:
    L = S.table()
    print('NO circuit with <=', k, 'gates: table closes,', sum(len(v) for v in L.values()), 'states',
          [len(L[j]) for j in range(k, 0, -1)], 'group', len(I.dsw) + 1, '%.0fs' % (time.time() - t))
except SystemExit as e:
    print('RESULT', str(e)[:90], '%.0fs' % (time.time() - t))
