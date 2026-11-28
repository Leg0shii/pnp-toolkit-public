# Layered memo table (mode m = false: a step word must differ from 0, ones, the base words and the live words),
# symmetric canonical lookup, and the lists of refuted K >= 2 children.  Ports of w3420/sym/mktable_sym.py,
# w3420/speed/common.py and rplan.py, with the instance as a parameter.
import itertools, collections, sys, time
from . import rule as cm
from .inst import dsw_fn


class Search:
    def __init__(self, I, log=sys.stderr):
        self.I = I
        self.n = I.n
        self.base10 = I.base10
        self.base12set = set(I.base12)
        self.sigs = [dsw_fn(L) for L in I.dsw]
        self.NC = {}
        self.log = log
        self.cap = None          # exploration only: give up when one level has more states than this

    def images(self, t):
        return [tuple(sorted(s(x) for x in t)) for s in self.sigs]

    def canon(self, t):
        return min([tuple(t)] + self.images(t))

    def nodes(self, t, k):
        """(branch nodes of the class rule, result) for state t with k steps left"""
        key = (t, k)
        r = self.NC.get(key)
        if r is None:
            n0 = cm.nodes
            res = cm.classP(list(t), k)
            r = self.NC[key] = (cm.nodes - n0, res)
        return r

    def children(self, l, k):
        """children of a state l of level k+1 (they have k steps left) that pass the side condition, size, cover"""
        L = len(l)
        out = []
        ls = set(l)
        for i in range(L):
            for j in range(i + 1, L):
                u = l[i]
                v = l[j]
                for w in (u & v, u | v):
                    if w in self.base12set or w in ls:
                        continue
                    for ka, kb in ((0, 0), (0, 1), (1, 0), (1, 1)):
                        if L - 1 + ka + kb > k + 1:
                            continue
                        t = tuple(sorted([w] + [x for x in l if (ka or x != u) and (kb or x != v)]))
                        if not cm.cover(t):
                            continue
                        out.append(t)
        return out

    def table(self):
        """levels[k] = set of canonical states with k steps left that the checker must expand"""
        n = self.n
        T = self.I.TARGET
        levels = {k: set() for k in range(n + 1)}
        b = len(self.base10)
        self.roots = 0
        for r in range(b + 1):
            for s in itertools.combinations(self.base10, r):
                if len(s) > n + 1 or not cm.cover(s):
                    continue
                self.roots += 1
                levels[n].add(self.canon(s))
        self.kids = 0
        t0 = time.time()
        for k in range(n, 0, -1):
            for l in sorted(levels[k]):
                for t in self.children(l, k - 1):
                    if all(x == T for x in t):
                        raise SystemExit('TARGET REACHED: the statement is false for this instance '
                                         '(state %r with %d steps left)' % (l, k))
                    if k - 1 == 0:
                        continue
                    self.kids += 1
                    if self.nodes(t, k - 1)[1]:
                        levels[k - 1].add(self.canon(t))
                if self.cap is not None and len(levels[k - 1]) > self.cap:
                    raise SystemExit('CAP: level %d has more than %d states' % (k - 1, self.cap))
            print('level', k, 'states', len(levels[k]), 'rule calls', len(self.NC),
                  '%.0fs' % (time.time() - t0), file=self.log, flush=True)
        self.layers = {k: levels[k] for k in range(1, n + 1)}
        self.layers[0] = set()
        return self.layers

    def plan(self, KT=2):
        """R[k] = {canonical refuted child with K >= KT at level k: branch nodes}; also checks closure"""
        layers = self.layers
        R = collections.defaultdict(dict)
        OCC = collections.defaultdict(collections.Counter)
        for lev in sorted(k for k in layers if k >= 1):
            k = lev - 1
            prev = layers[k]
            for l in layers[lev]:
                for t in self.children(l, k):
                    if k == 0 or t in prev:
                        continue
                    K = k + 1 - len(t)
                    if K >= KT:
                        ct = self.canon(t)
                        if ct in prev:
                            continue
                        nn, r = self.nodes(ct, k)
                        if r:
                            raise SystemExit('NOT CLOSED (K >= %d child passes the rule): %r' % (KT, ct))
                        R[k][ct] = nn
                        OCC[k][ct] += 1
                    else:
                        if self.nodes(t, k)[1] and not any(x in prev for x in self.images(t)):
                            raise SystemExit('NOT CLOSED: %r' % (t,))
        self.Rall = dict(R)
        self.OCC = dict(OCC)
        self.R = self.Rall
        return self.R

    def select(self, max_bytes=None, min_occ=2, state_cap=9000):
        """Choose which refuted K >= 2 children get an entry in the R lists.  An entry is checked once in its own
        chunk; without it the class rule runs at every parent that produces the child (same result, more kernel
        time).  Any subset is sound.
        1. state_cap: no single table state may cost more than this many units to expand (one state = one
           indivisible `decide +kernel`; the kernel's memory for a declaration grows with its work, about 25 MB per
           1000 units, and that spike sits on top of the verifier's baseline) -> its most expensive K >= 2 children
           are moved into the R lists first.
        2. entries met at >= min_occ parents (they save kernel time), by saving per byte, while the lists stay
           under max_bytes."""
        R = collections.defaultdict(dict)
        used = 0

        def size_of(ct):
            return len(','.join(map(str, ct))) + 16

        if state_cap is not None:
            self.R = {}
            for lev in sorted(k for k in self.layers if k >= 1):
                k = lev - 1
                prev = self.layers[k]
                for l in self.layers[lev]:
                    c = self.scost(l, k)
                    if c <= state_cap:
                        continue
                    kids = {}
                    for t in self.children(l, k):
                        if k == 0 or t in prev or k + 1 - len(t) < 2:
                            continue
                        ct = self.canon(t)
                        if ct in prev or ct in R[k]:
                            continue
                        kids[ct] = kids.get(ct, 0) + 20 + self.nodes(ct, k)[0]
                    for ct, sav in sorted(kids.items(), key=lambda x: -x[1]):
                        if c <= state_cap:
                            break
                        R[k][ct] = self.Rall[k][ct]
                        used += size_of(ct)
                        c -= sav
        forced = used
        cand = []
        for k, rk in self.Rall.items():
            for ct, nn in rk.items():
                occ = self.OCC[k][ct]
                if occ < min_occ or ct in R[k]:
                    continue
                size = size_of(ct)
                cand.append(((occ - 1) * (nn + 20) / size, size, k, ct))
        cand.sort(reverse=True)
        for dens, size, k, ct in cand:
            if max_bytes is not None and used + size > max_bytes:
                break
            used += size
            R[k][ct] = self.Rall[k][ct]
        self.R = {k: v for k, v in R.items() if v}
        self.Rbytes = used
        self.Rforced = forced
        return self.R

    def max_state_cost(self):
        return max([self.scost(l, k - 1) for k in self.layers if k >= 1 for l in self.layers[k]] or [0])

    def total_cost(self):
        """(table units, R-list units): kernel work estimate; about 1.0e-4 s per unit on this machine (3420)"""
        t = sum(self.scost(l, k - 1) for k in self.layers if k >= 1 for l in self.layers[k])
        r = sum(nn + 20 for rk in self.R.values() for nn in rk.values())
        return t, r

    def scost(self, l, k):
        """kernel cost estimate of expanding state l (level k+1), in the units of w3420/speed/gen_r.py"""
        prev = self.layers[k]
        L = len(l)
        c = 3.0 * L * (L - 1)
        for t in self.children(l, k):
            c += 7
            if k == 0 or t in prev:
                continue
            if k + 1 - len(t) >= 2:
                c += 10
                ct = self.canon(t)
                if ct in prev or ct in self.R.get(k, ()):
                    continue
                c += 20 + self.nodes(ct, k)[0]
                continue
            c += 20 + self.nodes(t, k)[0]
        return c
