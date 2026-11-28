# Exploration helpers for NOT-gate statements (python only).
# Standard labelling of Petersen-minus-a-vertex: 9 vertices, 12 edges.
import sys, time, itertools
sys.path.insert(0, '/home/pnp/pnp-toolkit/gen')
from pnpgen import rule as cm, inst, search

EDGES = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 6), (2, 7), (3, 8), (5, 7), (6, 8), (8, 5)]


def f_edges(edges):
    def f(a):
        return any((a >> i) & 1 and (a >> j) & 1 for i, j in edges)
    return f


def words(rows_assign, cols):
    """cols: list of functions assignment -> bool; word bit r = col(rows_assign[r])"""
    return [sum(1 << r for r, a in enumerate(rows_assign) if c(a)) for c in cols]


def run(ones_rows, zero_rows, cols, n, log=None, quiet=False, cap=None):
    """ones_rows / zero_rows: assignments (ints) where the target is 1 / 0.  Returns (closed, info)."""
    rows_assign = list(ones_rows) + list(zero_rows)
    A, B = len(ones_rows), len(zero_rows)
    cm.set_grid(A, B)
    I = inst.Inst()
    I.n = n
    base = words(rows_assign, cols)
    I.base10 = sorted(set(base))
    I.ONES = (1 << (A + B)) - 1
    I.base12 = [0, I.ONES] + I.base10
    I.TARGET = (1 << A) - 1
    I.dsw = [[(0, 1)]]
    S = search.Search(I, log=open('/dev/null', 'w') if quiet else sys.stderr)
    S.cap = cap
    t = time.time()
    try:
        L = S.table()
        return True, dict(states=sum(len(v) for v in L.values()), levels=[len(L[k]) for k in range(n, 0, -1)],
                          roots=S.roots, sec=time.time() - t, S=S)
    except SystemExit as e:
        return False, dict(msg=str(e)[:200], sec=time.time() - t)
