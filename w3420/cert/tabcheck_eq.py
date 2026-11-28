#!/usr/bin/env python3
"""Independent closure check of a layered table for the ORIGINAL statement (m = false):
every child (step word not equal to any word of base12 or of the live list; size; cover) of a table state at layer s
is in layer s-1 or is rejected by spec.class_rule.  usage: tabcheck_eq.py <table> [sym]"""
import sys, json
import spec
BASE12 = [0, spec.ONES] + spec.BASE
tab = {}
for line in open(sys.argv[1]):
    f = line.split()
    if not f: continue
    s = int(f[0]); n = int(f[1]); ws = tuple(int(x) for x in f[2:2 + n]); assert len(ws) == n and list(ws) == sorted(ws)
    tab.setdefault(s, set()).add(ws)
SYM = len(sys.argv) > 2
rp = json.load(open('../search/aut.json'))['rowperms'] if SYM else None
def ap(g, w):
    x = 0
    for r in range(24):
        if (w >> r) & 1: x |= 1 << rp[g][r]
    return x
def canon(t):
    if not SYM: return t
    return min(tuple(sorted(ap(g, x) for x in t)) for g in range(4))
roots = {canon(tuple(sorted(spec.BASE[:9]))), canon(tuple(sorted(spec.BASE)))}
assert roots <= tab[14], 'roots missing'
kids = kept = 0; ref = {}
for s in sorted(tab, reverse=True):
    for L in tab[s]:
        n = len(L)
        for i in range(n):
            for j in range(i + 1, n):
                a, b = L[i], L[j]
                for w in (a & b, a | b):
                    if w in BASE12 or w in L: continue
                    for ka in (0, 1):
                        for kb in (0, 1):
                            n2 = n - 1 + ka + kb
                            if n2 > s: continue
                            t = tuple(sorted([x for k, x in enumerate(L) if not (k == i and not ka) and not (k == j and not kb)] + [w]))
                            if n2 == 1:
                                assert w != spec.T, 'TARGET REACHED'
                                continue
                            if not spec.covered(t): continue
                            if s - 1 == 0: continue
                            kids += 1
                            if canon(t) in tab.get(s - 1, ()): kept += 1; continue
                            K = s - n2
                            assert not spec.class_rule(t, K), ('child neither in table nor refuted', s, L, t)
                            ref[K] = ref.get(K, 0) + 1
print('table', sys.argv[1], 'states', sum(len(v) for v in tab.values()), 'layers', {s: len(tab[s]) for s in sorted(tab, reverse=True)})
print('children', kids, 'kept', kept, 'refuted by K', dict(sorted(ref.items())), '-> CLOSED')
