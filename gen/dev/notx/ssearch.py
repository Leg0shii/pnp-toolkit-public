# EXPLORATION ONLY: layered table for traces with AND / OR / NOT steps and the signed rule of srule.py.
#   python3 ssearch.py <case> <n> [cap]
import sys, time, itertools
sys.path.insert(0, '/home/pnp/pnp-toolkit/gen/dev/notx')
sys.path.insert(0, '/home/pnp/pnp-toolkit/gen')
import srule as cm
from common import EDGES, f_edges, words

def table(base, ONES, T, n, cap, allow_not=True):
    b12 = set([0, ONES] + base)
    levels = {k: set() for k in range(n + 1)}
    for r in range(len(base) + 1):
        for s in itertools.combinations(sorted(base), r):
            if len(s) <= n + 1 and cm.cover(s):
                levels[n].add(s)
    NC = {}
    t0 = time.time()
    for k in range(n, 0, -1):
        for l in sorted(levels[k]):
            L = len(l); ls = set(l); kids = []
            for i in range(L):
                u = l[i]
                if allow_not:
                    w = ONES ^ u
                    if w not in b12 and w not in ls:
                        for ka in (0, 1):
                            if L + ka <= k:
                                kids.append(tuple(sorted([w] + [x for x in l if ka or x != u])))
                for j in range(i + 1, L):
                    v = l[j]
                    for w in (u & v, u | v):
                        if w in b12 or w in ls:
                            continue
                        for ka, kb in ((0, 0), (0, 1), (1, 0), (1, 1)):
                            if L - 1 + ka + kb > k:
                                continue
                            kids.append(tuple(sorted([w] + [x for x in l if (ka or x != u) and (kb or x != v)])))
            for t in kids:
                if not cm.cover(t):
                    continue
                if all(x == T for x in t):
                    return 'TARGET REACHED from %r with %d steps left' % (l, k)
                if k - 1 == 0:
                    continue
                r = NC.get((t, k - 1))
                if r is None:
                    r = NC[(t, k - 1)] = cm.classP(list(t), k - 1)
                if r:
                    levels[k - 1].add(t)
                    if cap and len(levels[k - 1]) > cap:
                        return 'CAP at level %d (%d rule calls, %.0fs); levels so far %r' % (
                            k - 1, len(NC), time.time() - t0, [len(levels[j]) for j in range(n, k - 2, -1)])
        print('level', k, 'states', len(levels[k]), 'rule calls', len(NC), '%.0fs' % (time.time() - t0), flush=True)
    return 'CLOSED %d states %r' % (sum(len(v) for v in levels.values()), [len(levels[j]) for j in range(n, 0, -1)])

if __name__ == '__main__':
    case = sys.argv[1]; n = int(sys.argv[2]); cap = int(sys.argv[3]) if len(sys.argv) > 3 else 20000
    f = f_edges(EDGES)
    ones = [(1 << i) | (1 << j) for i, j in EDGES]
    zeros = [a for a in range(512) if not f(a) and all(f(a | (1 << i)) for i in range(9) if not (a >> i) & 1)]
    X = lambda i: (lambda a: bool((a >> i) & 1))
    cols = [X(i) for i in range(9)]
    allow_not = True
    if case == '4852':      # inputs + NOT x0 + (x1 or x3), any NOT gates, 13 gates
        cols += [lambda a: not a & 1, lambda a: bool(a & 2) or bool(a & 8)]
    elif case == 'mono3420':  # sanity: monotone instance with the signed rule switched to NOT-free steps
        cols += [lambda a: bool(a & 1) or bool(a & 8)]
        allow_not = False
    elif case == 'not3420':   # OR(x0,x3) base, NOT steps allowed
        cols += [lambda a: bool(a & 1) or bool(a & 8)]
    cm.set_grid(len(ones), len(zeros))
    base = sorted(set(words(ones + zeros, cols)))
    ONES = (1 << (len(ones) + len(zeros))) - 1
    print(case, 'n', n, 'grid', len(ones), 'x', len(zeros), 'base', len(base), flush=True)
    print(table(base, ONES, (1 << len(ones)) - 1, n, cap, allow_not))
