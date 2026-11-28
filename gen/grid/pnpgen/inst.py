# Instance = config in canonical layout.
#
# Config (JSON), words are integers, bit r = value of the word in truth-table row r (statement layout):
#   step        desk id, e.g. L-meta-3420
#   rows        number of truth-table rows (24 for the family)
#   inputs      the gadget's input words, in statement order
#   first_gate  word of the fixed first gate, or {op: or|and, args: [i, j]} over the inputs
#   extra       further fixed words appended to the base (optional, e.g. a fixed second gate)
#   ops         allowed gate operations (must be [and, or])
#   ones_const  whether the all-ones word may be used as an operand / appear as a step (0 is handled the same way)
#   gate_bound  n: the proof shows that no trace with <= n further steps contains the target
#   target      target word
#   symmetry    auto | list of row permutations p (statement layout; row r goes to row p[r]) that fix the
#               base set and the target (generators or the whole group; the generator closes them)
#   statement   {shape: <name>, ...}  how the desk statement is phrased (see pnpgen/shapes.py)
import json, random, itertools
from . import rule

MAXA = 16          # the hull code ORs at most 16 fields (one-rows)
MAXB = 16          # rowsOf ORs the bits of one field with 4 shifts (zero-rows)


class Inst:
    pass


def popcount(x):
    return bin(x).count('1')


def apply_rowperm(p, w):
    """bit r of w moves to bit p[r]"""
    x = 0
    for r, q in enumerate(p):
        if (w >> r) & 1:
            x |= 1 << q
    return x


def load(path):
    cfg = json.load(open(path))
    I = Inst()
    I.cfg = cfg
    I.step = cfg['step']
    I.ns = 'PEqualNP.Outside.' + I.step.replace('-', '_')
    rows = cfg['rows']
    I.rows = rows
    ones = (1 << rows) - 1
    inputs = list(cfg['inputs'])
    fg = cfg.get('first_gate')
    base_s = list(inputs)
    if isinstance(fg, dict):
        a, b = fg['args']
        w = inputs[a] | inputs[b] if fg['op'] == 'or' else inputs[a] & inputs[b]
        base_s.append(w)
    elif fg is not None:
        base_s.append(fg)
    base_s += list(cfg.get('extra', []))
    assert sorted(cfg.get('ops', ['and', 'or'])) == ['and', 'or'], 'only AND/OR traces are supported'
    target_s = cfg['target']
    assert all(0 <= w <= ones for w in base_s + [target_s])
    assert len(set(base_s)) == len(base_s), 'base words must be distinct'
    I.n = cfg['gate_bound']
    I.ones_const = bool(cfg.get('ones_const', True))
    # canonical layout: rows where the target is 1 first (bits 0..A-1), then the rows where it is 0
    E = [r for r in range(rows) if (target_s >> r) & 1]
    N = [r for r in range(rows) if not (target_s >> r) & 1]
    A = len(E)
    if not (1 <= A <= MAXA and 2 <= len(N) <= MAXB):
        raise SystemExit('unsupported grid: %d rows, %d one-rows x %d zero-rows of the target; the Lean templates '
                         'handle at most %d x %d' % (rows, len(E), len(N), MAXA, MAXB))
    I.A, I.B = A, len(N)
    rule.set_grid(I.A, I.B)
    I.ps = E + N                      # canonical bit i = statement bit ps[i]
    I.identity_layout = I.ps == list(range(rows))
    inv = [0] * rows
    for i, r in enumerate(I.ps):
        inv[r] = i                    # statement row r -> canonical bit inv[r]
    I.to_canon = lambda w: apply_rowperm(inv, w)
    I.ONES = ones
    I.TARGET = (1 << A) - 1
    assert I.to_canon(target_s) == I.TARGET
    I.base_s = base_s
    I.target_s = target_s
    I.base_c = [I.to_canon(w) for w in base_s]       # statement order
    I.base10 = sorted(I.base_c)                       # Lean base10 (sorted)
    I.base12 = [0, ones] + I.base10
    assert I.TARGET not in I.base12, 'target is a base word'
    # symmetry group, as row permutations of the canonical layout
    sym = cfg.get('symmetry', 'auto')
    if sym == 'auto':
        G = auto_sym(I.base10, rows, A)
    else:
        gens = []
        for p in sym:
            q = [0] * rows
            for r in range(rows):
                q[inv[r]] = inv[p[r]]
            gens.append(tuple(q))
        G = close_group(gens, rows)
    for p in G:
        assert all((r < A) == (p[r] < A) for r in range(rows)), 'symmetry does not fix the target'
        assert sorted(apply_rowperm(p, w) for w in I.base10) == I.base10, 'symmetry does not fix the base set'
    ident = tuple(range(rows))
    I.group = [p for p in sorted(G) if p != ident]
    I.order = len(I.group) + 1
    I.dsw = [dsw_layers(p, rows) for p in I.group]
    if not I.dsw:
        I.dsw = [[(0, 1)]]          # no symmetry: one identity network keeps the Lean templates uniform
        I.group = [ident]
    return I


def close_group(gens, rows):
    ident = tuple(range(rows))
    G = {ident}
    frontier = [ident]
    while frontier:
        nxt = []
        for p in frontier:
            for g in gens:
                q = tuple(g[p[r]] for r in range(rows))
                if q not in G:
                    G.add(q)
                    nxt.append(q)
        frontier = nxt
    return G


def auto_sym(base, rows, A):
    """all row permutations (one-rows to one-rows, zero-rows to zero-rows) mapping the base set onto itself"""
    b = len(base)
    col = [tuple((base[j] >> r) & 1 for j in range(b)) for r in range(rows)]
    halves = [range(0, A), range(A, rows)]
    for h in halves:
        assert len(set(col[r] for r in h)) == len(h), 'two rows agree on all base words'
    out = []
    sigma = []

    def ok():
        k = len(sigma)
        for h in halves:
            m1 = sorted(tuple(col[r][j] for j in range(k)) for r in h)
            m2 = sorted(tuple(col[r][sigma[j]] for j in range(k)) for r in h)
            if m1 != m2:
                return False
        return True

    def rec():
        if len(sigma) == b:
            # row r (vector v) goes to the row r' whose vector v' satisfies v'[sigma[j]] = v[j]
            p = [None] * rows
            for h in halves:
                idx = {tuple(col[r][sigma[j]] for j in range(b)): r for r in h}
                for r in h:
                    p[r] = idx[col[r]]
            out.append(tuple(p))
            return
        for c in range(b):
            if c in sigma:
                continue
            sigma.append(c)
            if ok():
                rec()
            sigma.pop()

    rec()
    return set(out)


def dsw_fn(layers):
    def f(x):
        for m, d in layers:
            t = ((x >> d) ^ x) & m
            x = x ^ t ^ (t << d)
        return x
    return f


def dsw_layers(p, rows):
    """delta-swap network (list of (mask, d): swap bits j and j+d for j in mask) realising: bit r -> bit p[r]"""
    n = rows
    seen = [False] * n
    b = list(range(n))
    a = list(range(n))
    for s in range(n):
        if seen[s]:
            continue
        cyc = [s]
        seen[s] = True
        x = p[s]
        while x != s:
            cyc.append(x)
            seen[x] = True
            x = p[x]
        k = len(cyc)
        for i in range(k):
            b[cyc[i]] = cyc[(-i) % k]
            a[cyc[i]] = cyc[(1 - i) % k]
    assert all(a[b[r]] == p[r] for r in range(n))
    layers = []
    for inv_ in (b, a):
        ds = {}
        for r in range(n):
            if inv_[r] > r:
                ds[inv_[r] - r] = ds.get(inv_[r] - r, 0) | (1 << r)
        for d, m in sorted(ds.items()):
            assert m & (m << d) == 0
            layers.append((m, d))
    f = dsw_fn(layers)
    rnd = random.Random(1)
    for x in [0, (1 << n) - 1] + [1 << i for i in range(n)] + [rnd.getrandbits(n) for _ in range(2000)]:
        assert f(x) == apply_rowperm(p, x)
    return layers
