# L-meta-3969 (FanInTwo, no NOT gate, 14 gates, first gate OR(w0, w6) in the statement's wire order).
import sys
sys.path.insert(0, '/home/pnp/pnp-toolkit/gen/dev/notx')
from common import *
WE = [(1, 0), (0, 5), (5, 8), (1, 2), (0, 4), (5, 7), (8, 3), (2, 7), (4, 3), (3, 2), (6, 1), (6, 8)]
f = f_edges(WE)
n = int(sys.argv[1]) if len(sys.argv) > 1 else 14
cols = [(lambda a, i=i: bool((a >> i) & 1)) for i in range(9)] + [lambda a: bool(a & 1) or bool((a >> 6) & 1)]
ones = [(1 << i) | (1 << j) for i, j in WE]
zeros = [a for a in range(512) if not f(a) and all(f(a | (1 << i)) for i in range(9) if not (a >> i) & 1)]
print(len(ones), len(zeros))
ok, info = run(ones, zeros, cols, n)
print('closed' if ok else 'NOT closed', {k: v for k, v in info.items() if k != 'S'})
