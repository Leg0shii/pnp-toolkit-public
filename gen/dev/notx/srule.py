# EXPLORATION ONLY (no Lean counterpart): signed version of the class rule for traces with NOT steps.
# Cell (e, m) = (one-row, zero-row) of the target.  P+(w) = cells with w(e) = 1, w(m) = 0; P-(w) = P+(not w).
# A word may be used in both polarities, so its cell set is P+(w) u P-(w); envelopes are "bi-rectangles"
# (a rectangle inside P+ and one inside P-).  Class hull = closure under "cells of the class in the same grid
# row or column have the same sign, each sign part is a rectangle" = hulls of the connected components.
A = 12
BC = 12
FULL = LOW = SH = 0
RW = {}
nodes = 0


def set_grid(a, b):
    global A, BC, FULL, LOW, SH
    A, BC = a, b
    FULL = (1 << (A * BC)) - 1
    LOW = (1 << BC) - 1
    SH = A * BC
    RW.clear()


def rects(x):
    J = (x >> A) ^ LOW
    Jc = J ^ LOW
    p = m = 0
    for e in range(A):
        if (x >> e) & 1:
            p |= J << (BC * e)
        else:
            m |= Jc << (BC * e)
    return p, m


def hull(p):
    rows = cols = 0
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


def closure(p):
    """union of the hulls of the connected components (cells sharing a grid row or column are connected)"""
    rowsets = []
    for e in range(A):
        b = (p >> (BC * e)) & LOW
        if b:
            rowsets.append([1 << e, b])
    comps = []
    for r, c in rowsets:
        merged = [r, c]
        rest = []
        for q in comps:
            if q[1] & merged[1]:
                merged[0] |= q[0]
                merged[1] |= q[1]
            else:
                rest.append(q)
        # merging can connect further components
        changed = True
        while changed:
            changed = False
            nr = []
            for q in rest:
                if q[1] & merged[1]:
                    merged[0] |= q[0]
                    merged[1] |= q[1]
                    changed = True
                else:
                    nr.append(q)
            rest = nr
        comps = rest + [merged]
    out = 0
    for r, c in comps:
        for e in range(A):
            if (r >> e) & 1:
                out |= c << (BC * e)
    return out


def rw(x):
    r = RW.get(x)
    if r is None:
        p, m = rects(x)
        r = RW[x] = (p | m, p, m)
    return r


def tw(l):
    o = t = 0
    for a in l:
        t |= o & a
        o |= a
    return t


def go(K, base, items, us, hs, cs):
    global nodes
    if not items:
        return True
    (a, h), rest = items[0], items[1:]
    bc = base
    for (a2, h2) in rest:
        bc |= a2
    for j in range(0, K + 1):
        if us[j] & h:
            continue
        nodes += 1
        us2 = list(us); hs2 = list(hs); cs2 = list(cs)
        us2[j] = us[j] | h
        hs2[j] = closure(us2[j])
        cs2[j] = cs[j] | a
        pre = 0
        ok = True
        for i in range(1, K + 1):
            pre |= cs2[i]
            if hs2[i] & ~(bc | pre):
                ok = False
                break
        if ok and go(K, base, rest, us2, hs2, cs2):
            return True
    return False


def classP(l, k, signed=True):
    K = max(k + 1 - len(l), 0)
    R = [rw(x) for x in l]
    As = [r[0] for r in R]
    t = tw(As)
    hs = [hull(r[1] & ~t) | hull(r[2] & ~t) for r in R]
    t2 = tw(hs)
    base = 0
    items = []
    for a, h in zip(As, hs):
        if h & t2 == 0:
            base |= a
        else:
            items.append((a, h))
    items.sort(key=lambda x: -sum(1 for y in items if y[1] & x[1]))
    return go(K, base, items, [0] * (K + 1), [0] * (K + 1), [0] * (K + 1))


def cover(l):
    o = 0
    for x in l:
        o |= rw(x)[0]
    return o == FULL
