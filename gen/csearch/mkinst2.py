# like mkinst.py, plus extra zero-rows: independent sets (non-maximal) chosen by a mode
# python3 mkinst2.py nv k edges nextra seed [maxsize-1 sets first]
import sys, random, itertools
sys.path.insert(0, '/home/user/pnp-toolkit/gen')
nv = int(sys.argv[1]); k = int(sys.argv[2])
edges = [tuple(map(int, e.split('-'))) for e in sys.argv[3].split(',')]
nextra = int(sys.argv[4]); seed = int(sys.argv[5]); mode = sys.argv[6] if len(sys.argv) > 6 else 'big'
adj = {v: set() for v in range(nv)}
for a, b in edges: adj[a].add(b); adj[b].add(a)
ind, mis = [], []
for m in range(1, 1 << nv):
    S = [v for v in range(nv) if (m >> v) & 1]
    if any(b in adj[a] for a in S for b in S): continue
    ind.append(m)
    if all((m >> v) & 1 or any(u in adj[v] for u in S) for v in range(nv)): mis.append(m)
non = [m for m in ind if m not in mis]
random.seed(seed)
if mode == 'big':
    non.sort(key=lambda m: (-bin(m).count('1'), random.random()))
else:
    random.shuffle(non)
extra = non[:nextra]
E = [(1 << a) | (1 << b) for a, b in edges]
rows = E + mis + extra
A, B = len(E), len(mis) + len(extra)
base10 = sorted(sum(((r >> i) & 1) << j for j, r in enumerate(rows)) for i in range(nv))
print(A, B, k, len(base10), 0)
print(' '.join(map(str, base10)))
