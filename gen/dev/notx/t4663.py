# L-meta-4663: Monotone2 circuit, 13 gates, over x0..x8, NOT x0, NOT x2.  Rows = minimal ones / maximal zeros of f
# in the order of the 11 "literal" inputs.
import sys
sys.path.insert(0, '/home/pnp/pnp-toolkit/gen/dev/notx')
from common import *
f = f_edges(EDGES)
NEG = [int(x) for x in sys.argv[1].split(',')] if len(sys.argv) > 1 else [0, 2]
n = int(sys.argv[2]) if len(sys.argv) > 2 else 13
cols = [(lambda a, i=i: bool((a >> i) & 1)) for i in range(9)] + [(lambda a, i=i: not (a >> i) & 1) for i in NEG]
def vec(a):
    return tuple(c(a) for c in cols)
def le(u, v):
    return all(x <= y for x, y in zip(u, v))
ones = [a for a in range(512) if f(a)]
zeros = [a for a in range(512) if not f(a)]
mino = [a for a in ones if not any(b != a and le(vec(b), vec(a)) for b in ones)]
maxz = [a for a in zeros if not any(b != a and le(vec(a), vec(b)) for b in zeros)]
print('minimal ones', len(mino), 'maximal zeros', len(maxz))
for cls in itertools.product([0, 1], repeat=len(NEG)):
    sel = lambda a: all(((a >> i) & 1) == c for i, c in zip(NEG, cls))
    print(cls, 'ones', sum(1 for a in mino if sel(a)), 'zeros', sum(1 for a in maxz if sel(a)))
ok, info = run(mino, maxz, cols, n)
print('ALL ROWS', len(mino), 'x', len(maxz), 'closed' if ok else 'NOT closed', {k: v for k, v in info.items() if k != 'S'})
# reduce to at most 16 one-rows: drop one (x0,x2)-class, or greedy
def cls_of(a):
    return tuple((a >> i) & 1 for i in NEG)
best = None
for drop in itertools.product([0, 1], repeat=len(NEG)):
    o = [a for a in mino if cls_of(a) != drop]
    if len(o) > 16:
        continue
    ok, info = run(o, maxz, cols, n, quiet=True, cap=300)
    print('drop ones of class', drop, len(o), 'x', len(maxz), 'closed' if ok else 'NOT closed', {k: v for k, v in info.items() if k != 'S'})
# greedy: remove rows one at a time, keeping the search closed and the table small
o = list(mino)
while len(o) > 16:
    cand = []
    for a in o:
        o2 = [b for b in o if b != a]
        ok, info = run(o2, maxz, cols, n, quiet=True, cap=300)
        if ok:
            cand.append((info['states'], a))
    if not cand:
        print('greedy stuck at', len(o)); break
    cand.sort()
    print('remove', cand[0], 'of', len(cand), 'possible')
    o.remove(cand[0][1])
print('greedy ones', o, 'zeros', maxz)
ok, info = run(o, maxz, cols, n, quiet=True, cap=300)
print(len(o), 'x', len(maxz), 'closed' if ok else 'NOT closed', {k: v for k, v in info.items() if k != 'S'})
