# Python mirror of the Lean class rule classP' (w3420/checker/classmirror.py), for the 12 x 12 grid of the
# canonical layout: bits 0..11 of a word = rows where the target is 1, bits 12..23 = rows where it is 0.
A = 12            # number of one-rows of the target (grid rows)
BC = 12           # number of zero-rows of the target (grid columns)
FULL = (1 << (A * BC)) - 1
LOW = (1 << BC) - 1
SH = A * BC


def set_grid(a, b):
    """search-only exploration of other grids (the Lean soundness part is 12 x 12)"""
    global A, BC, FULL, LOW, SH
    A, BC = a, b
    FULL = (1 << (A * BC)) - 1
    LOW = (1 << BC) - 1
    SH = A * BC
    RW.clear()


def rectW(x):
    J = (x >> A) ^ LOW
    r = 0
    for e in range(A):
        if (x >> e) & 1:
            r |= J << (BC * e)
    return r


def hull(p):
    p &= FULL
    rows = 0
    cols = 0
    for e in range(A):
        b = (p >> (BC * e)) & LOW
        if b:
            rows |= 1 << e
            cols |= b
    r = 0
    for e in range(A):
        if (rows >> e) & 1:
            r |= cols << (BC * e)
    return r


def tw(l):
    o = t = 0
    for a in l:
        t |= o & a
        o |= a
    return t


def fld(x, i):
    return (x >> (SH * i)) & FULL


def put(x, i, v):
    return x | (v << (SH * i))


def chk(bc, hs, cs, K):
    pre = 0
    for i in range(1, K + 1):
        pre |= fld(cs, i)
        h = fld(hs, i)
        if h & (bc | pre) != h:
            return False
    return True


nodes = 0


def go(K, base, items, us, hs, cs):
    global nodes
    if not items:
        return True
    (a, h), rest = items[0], items[1:]
    bc = base
    for (a2, h2) in rest:
        bc |= a2
    for j in range(0, K + 1):
        if fld(us, j) & h:
            continue
        nodes += 1
        us2 = put(us, j, h)
        hs2 = put(hs, j, hull(fld(us, j) | h))
        cs2 = put(cs, j, a)
        if chk(bc, hs2, cs2, K) and go(K, base, rest, us2, hs2, cs2):
            return True
    return False


def sortD(items):
    deg = lambda x: sum(1 for y in items if y[1] & x[1])
    out = []
    for x in reversed(items):
        i = 0
        while i < len(out) and not (deg(out[i]) < deg(x)):
            i += 1
        out.insert(i, x)
    return out


RW = {}


def rw(x):
    r = RW.get(x)
    if r is None:
        r = RW[x] = rectW(x)
    return r


def classP(l, k):
    """True = the state (l, k steps left) passes the class rule (cannot be pruned)."""
    K = k + 1 - len(l)
    if K < 0:
        K = 0
    As = [rw(x) for x in l]
    t = tw(As)
    hs = [hull(a & (t ^ FULL)) for a in As]
    t2 = tw(hs)
    base = 0
    items = []
    for a, h in zip(As, hs):
        if h & t2 == 0:
            base |= a
        else:
            items.append((a & FULL, h))
    if K > 1:
        items = sortD(items)
    return go(K, base, items, 0, 0, 0)


def cover(l):
    o = 0
    for x in l:
        o |= rw(x)
    return o == FULL
