# formula-system root test on the faces G11 - v (L-meta-4833: s <= 18, i.e. s + 1 = 19)
import sys
from layer3 import *
G11 = GR['G11'][1]
v = int(sys.argv[1])
ed = [e for e in G11 if v not in e]
used = sorted(set(x for e in ed for x in e)); mp = {x: i for i, x in enumerate(used)}
ed2 = [(mp[a], mp[b]) for a, b in ed]
for spec in sys.argv[2].split(','):
    J, x = map(int, spec.split(':'))
    U = 2 * J + x; R = 19 + J - U
    ok, dt, res, sz = solve(len(used), ed2, R, J, U)
    print('face G11-%d' % v, 's+1=19', 'J=%d uses=%d input tiles=%d' % (J, U, R), 'SAT' if ok else 'UNSAT', '%.1fs' % dt, flush=True)
