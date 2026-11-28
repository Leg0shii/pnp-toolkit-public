"""Live-wire atlas search in the shape of the merged L_meta_10856 (free negations, ops 0..3)."""
import sys
M512 = (1 << 512) - 1
P = 2305843009213693951
def inp(j): return sum(1 << r for r in range(512) if (r >> j) & 1)
INPUTS = [inp(j) for j in range(9)]
def binw(d, a, b, mask=M512):
    if d == 0: return a & b
    if d == 1: return a | b
    if d == 2: return a & ~b & mask
    return ~a & b & mask
def keyWord(v):
    n = v % P
    return (n * n % P * (n + 7) + 971 * n) % P  # cubic: the quadratic key collided (w10, 12821+)
def bit(r, w): return (w >> r) & 1

class Fail(Exception): pass

def _rowmask(pred):
    return sum(1 << r for r in range(512) if pred(r))
_SWM = {}
def swapw(w, swaps):
    """word w with inputs swapped by the disjoint transpositions swaps (an involution on rows)."""
    for i, j in swaps:
        if i > j: i, j = j, i
        if (i, j) not in _SWM:
            A = _rowmask(lambda r: (r >> i) & 1 and not (r >> j) & 1)
            B = _rowmask(lambda r: (r >> j) & 1 and not (r >> i) & 1)
            _SWM[(i, j)] = (A, B, M512 & ~(A | B), (1 << j) - (1 << i))
        A, B, K, d = _SWM[(i, j)]
        w = (w & K) | ((w & A) << d) | ((w & B) >> d)
    return w

class Atlas:
    def __init__(self, roots, T, top, npairs=152, maxrows=60000, SB=None, verbose=False, mirror=None):
        """roots: input indices (<9). T: target word. SB: slice bound for dead-row cuts (6 roots only)."""
        self.roots, self.T, self.top, self.SB = roots, T, top, SB
        self.mirror = mirror or []   # disjoint input transpositions (i, j) fixing T
        self.mkeys = {}
        R = [INPUTS[j] for j in roots]
        rows = []
        for m in range(1 << len(roots)):
            r = 0
            for t, j in enumerate(roots):
                if m >> t & 1: r |= 1 << j
            rows.append(r)
        pos = [r for r in rows if bit(r, T)]; neg = [r for r in rows if not bit(r, T)]
        import os, random
        mode = os.environ.get('PAIRS', 'dist')
        pairs = sorted(((bin(p ^ q).count('1'), p, q) for p in pos for q in neg))
        if mode.startswith('rand'):
            rnd = random.Random(int(mode[4:] or 1)); rnd.shuffle(pairs)
        elif mode == 'far':
            pairs = pairs[::-1]
        elif mode == 'mix':
            pairs = pairs[:npairs // 2] + pairs[::-1][:npairs - npairs // 2]
        pairs = [(p, q) for _, p, q in pairs][:npairs]
        while len(pairs) < npairs: pairs.append(pairs[0])
        self.pairs = pairs
        self.B = (1 << npairs) - 1
        def sig(w): return (sum(bit(p, w) << i for i, (p, q) in enumerate(pairs)),
                            sum(bit(q, w) << i for i, (p, q) in enumerate(pairs)))
        self.first = [(w, sig(w)) for w in R]
        self.hints = [0]
        if SB is not None:
            assert len(roots) == 6
            self.ch = []
            for j in range(6):
                d = ~R[j] & M512
                tab = {}
                for op in range(4):
                    for a in range(6):
                        for b in range(6):
                            v = binw(op, R[a], R[b]) & d
                            tab.setdefault(v, op * 36 + a * 6 + b)
                self.ch.append((d, tab))
        self.ok = False
        try:
            self.run(maxrows, verbose); self.ok = True
        except Fail as e:
            self.why = str(e)

    def dead(self, words, k):
        R = [w for w, _ in self.first]
        best = None
        for j in range(6):
            d, tab = self.ch[j]
            pool = set((w & d) for w in R)
            c = 0; cs = []
            okk = True
            for w in words:
                m = w & d
                if m == 0 or m == d: c += 1; continue
                if m in pool or ((~w) & d) in pool: continue
                if m in tab: b = tab[m]
                elif ((~w) & d) in tab: b = tab[(~w) & d]
                else: okk = False; break
                cs.append(b)
                op, a, bb = b // 36, b // 6 % 6, b % 6
                pool.add(binw(op, R[a], R[bb]) & d)
            if not okk or len(cs) > 7: continue
            sb = self.SB[j] if isinstance(self.SB, list) else self.SB
            if k + len(cs) < sb + c:
                h = (j + 1) + 8 * len(cs) + sum(b << (6 + 8 * t) for t, b in enumerate(cs))
                if best is None or len(cs) < best[0]: best = (len(cs), h)
        if best is None: return 0
        h = best[1]
        if h not in self.hints: self.hints.append(h)
        return self.hints.index(h)

    def bank_of(self, gates):
        B = self.B
        bank = list(self.first)
        for (ia, ib, op) in gates:
            a, b = bank[ia], bank[ib]
            bank.append((binw(op, a[0], b[0]), (binw(op, a[1][0], b[1][0], B), binw(op, a[1][1], b[1][1], B))))
        return bank

    def run(self, maxrows, verbose):
        n0 = len(self.first); B = self.B; T = self.T
        # w5 2026-11-26: a slice whose target IS a root (or its negation) needs 0 gates; without this check the
        # empty search 'proved' bound top+1 and Lean refuted the top row (L-meta-15773 slice 1: blockOK false)
        if any(w == T or w == (~T & M512) for w, _ in self.first): raise Fail('target is a root word')
        levels = {self.top: [((), (1 << n0) - 1, 0)]}
        self.levels = levels
        self.keys = {self.top: [sum(keyWord(w) for w, _ in self.first)]}
        total = 1
        for k in range(self.top, 0, -1):
            nxt = {}; order = []; keys = []; mseen = set(); mk = []
            for (gates, mask, hint) in levels[k]:
                if hint: continue
                bank = self.bank_of(gates)
                idx = [i for i in range(len(bank)) if mask >> i & 1]
                ws = [bank[i] for i in idx]
                words = set(w for w, _ in ws)
                n = len(ws)
                cols = [(s[0] ^ s[1]) for _, s in ws]
                for x in range(n):
                    for y in range(x + 1, n):
                        a, b = ws[x], ws[y]
                        for op in (0, 1, 2, 3):
                            zw = binw(op, a[0], b[0])
                            zs = (binw(op, a[1][0], b[1][0], B), binw(op, a[1][1], b[1][1], B))
                            zc = zs[0] ^ zs[1]
                            for ka in (False, True):
                                for kb in (False, True):
                                    ln = 1 + n - (0 if ka else 1) - (0 if kb else 1)
                                    if ln > k: continue
                                    cov = zc
                                    for t in range(n):
                                        if (t == x and not ka) or (t == y and not kb): continue
                                        cov |= cols[t]
                                    if cov != B: continue
                                    if zw == 0 or zw == M512 or zw in words: continue
                                    restidx = [idx[t] for t in range(n) if not ((t == x and not ka) or (t == y and not kb))]
                                    cwl = [zw] + [bank[i][0] for i in restidx]
                                    cw = frozenset(cwl)
                                    if T in cw: raise Fail('target reached at level %d' % (k - 1))
                                    if cw in nxt or cw in mseen: continue
                                    if self.mirror:
                                        mcw = frozenset(swapw(w, self.mirror) for w in cw)
                                        if mcw != cw and mcw in nxt:
                                            mseen.add(cw)
                                            mk.append((sum(keyWord(w) for w in cw), 2 * nxt[mcw] + 1))
                                            continue
                                    ng = gates + ((idx[x], idx[y], op),)
                                    nb = len(bank)
                                    nm = (1 << nb) | sum(1 << i for i in restidx)
                                    hint = self.dead(cwl, k - 1) if self.SB is not None and k - 1 >= 1 else 0
                                    nxt[cw] = len(order); order.append((ng, nm, hint))
                                    keys.append(sum(keyWord(w) for w in cw))
                                    if total + len(order) > maxrows: raise Fail('too many rows')
            levels[k - 1] = order; self.keys[k - 1] = keys; self.mkeys[k - 1] = mk
            total += len(order)
            if verbose: print('level', k - 1, len(order), sum(1 for o in order if o[2]), file=sys.stderr)
            if not order: break
        self.total = total
        if len(self.hints) > 511: raise Fail('too many hints')

def exact(roots, T, lo, hi, **kw):
    """Largest L in [lo,hi] such that the search proves Lower L (top=L-1); returns (L, atlas)."""
    best = None
    for L in range(lo, hi + 1):
        a = Atlas(roots, T, L - 1, **kw)
        if not a.ok: break
        best = (L, a)
    return best
