# python3 mkinst.py <nvertices> <k> <edges a-b,...> > inst.txt   (graph edge function; rows = edges + maximal independent sets)
import sys
sys.path.insert(0, '/home/user/pnp-toolkit/gen')
from pnpgen import inst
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
rows = E + mis
A, B = len(E), len(mis)
base10 = sorted(sum(((r >> i) & 1) << j for j, r in enumerate(rows)) for i in range(nv))
perms = [p for p in sorted(inst.auto_sym(base10, A + B, A)) if p != tuple(range(A + B))]
print(A, B, k, len(base10), len(perms))
print(' '.join(map(str, base10)))
for p in perms: print(' '.join(map(str, p)))
