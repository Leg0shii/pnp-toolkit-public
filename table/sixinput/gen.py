"""gen.py L-meta-N out.lean : one-NOT 7-vertex positive ('one NOT gate saves nothing on edges ...').
Lower bound by the live-wire atlas search of the merged L_meta_10856 (same repository, Apache-2.0),
regenerated for this graph; monotone witness by SAT."""
import sys, os, re, json, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from search import *

HERE = os.path.dirname(os.path.abspath(__file__))
GAPS = os.environ.get('GAPS', 'gaps.json')

def log(*a): print(*a, file=sys.stderr, flush=True)

def chunks_lean(name, stream):
    out = [f"def {name} : Nat → Nat"]
    i = 0
    while stream >> (8192 * i):
        out.append(f"  | {i} => {hex((stream >> (8192 * i)) & ((1 << 8192) - 1))}")
        i += 1
    if i == 0: out.append("  | 0 => 0x0")
    out.append("  | _ => 0")
    return "\n".join(out)

def perfect_hash(keys):
    n = len(keys)
    S = max(1, int(n * 1.2) + 1)
    M = max(1, n // 3)
    for attempt in range(200):
        buckets = {}
        for t, h in enumerate(keys): buckets.setdefault(h % M, []).append(t)
        used = {}; disp = [0] * M; ok = True
        for bkt in sorted(buckets, key=lambda b: -len(buckets[b])):
            items = buckets[bkt]
            for dd in range(S):
                slots = [(keys[t] // M + dd) % S for t in items]
                if len(set(slots)) == len(slots) and not any(s in used for s in slots):
                    for s, t in zip(slots, items): used[s] = t
                    disp[bkt] = dd; break
            else:
                ok = False; break
        if ok: return M, S, disp, used
        S += max(1, S // 10)
    raise Fail('hash')

def _mph_try(keys, M, S, nrow=None):
    nrow = len(keys) if nrow is None else nrow     # keys[:nrow] must land in slots < nrow, the rest in slots >= nrow
    buckets = {}
    for t, h in enumerate(keys): buckets.setdefault(h % M, []).append(t)
    used = {}; disp = [0] * M
    for bkt in sorted(buckets, key=lambda b: -len(buckets[b])):
        items = buckets[bkt]; base = [keys[t] // M for t in items]
        if len(set(b % S for b in base)) < len(base): return None
        for dd in range(S):
            slots = [(b + dd) % S for b in base]
            if not any(s in used or ((s < nrow) != (t < nrow)) for s, t in zip(slots, items)):
                for s, t in zip(slots, items): used[s] = t
                disp[bkt] = dd; break
        else: return None
    return M, S, disp, used

def minimal_hash(keys, nrow=None):
    """Minimal perfect hash (S = number of keys): slot = (h/M + disp[h % M]) % S. Rows are then stored in slot order,
    so the slot IS the row index and no code table is needed. None if no M in the tried range works."""
    n = len(keys)
    for M in sorted(set(max(1, n // 3 + j) for j in range(0, 400, 7))):
        r = _mph_try(keys, M, n, nrow)
        if r: return r
    return None

def emit_atlas(X, a):
    """Lean text for atlas X (name like g6) from Atlas a."""
    n0 = len(a.first); top = a.top
    tips = a.SB is not None
    hw = 9 if tips else 0
    L = []
    Ndefs, Rdefs, Hdefs, Idefs = [], [], [], []
    for k in range(top, -1, -1):
        rows = a.levels.get(k, [])
        if not rows: continue
        mk = getattr(a, 'mkeys', {}).get(k, [])
        mph = minimal_hash(list(a.keys[k]) + [key for key, _ in mk], len(rows)) if os.environ.get('COMPACT') == '1' else None
        if mph:
            perm = [mph[3][s] for s in range(len(rows))]          # slot s holds old row perm[s]
            inv = {t: s for s, t in enumerate(perm)}
            mcodes = [mk[mph[3][s] - len(rows)][1] for s in range(len(rows), len(rows) + len(mk))]
            mcodes = [2 * inv[c // 2] + 1 for c in mcodes]          # mirror code 2*row+1, row renumbered
            rows = [rows[t] for t in perm]
            a.levels[k] = rows; a.keys[k] = [a.keys[k][t] for t in perm]
        d = top - k
        reclen = 10 * d + n0 + d
        rowlen = reclen + hw
        stream = 0; pos = 0
        for (gates, mask, hint) in rows:
            v = 0
            for t, (ia, ib, op) in enumerate(gates):
                assert ia < 16 and ib < 16
                v |= (ia | (ib << 4) | (op << 8)) << (10 * t)
            v |= mask << (10 * d)
            assert v < (1 << reclen)
            stream |= v << pos
            if tips: stream |= hint << (pos + reclen)
            pos += rowlen
        keys = list(a.keys[k]) + [key for key, _ in mk]
        codes = [2 * t for t in range(len(a.keys[k]))] + [c for _, c in mk]
        assert len(set(keys)) == len(keys), 'hash key collision'
        if mph:
            M, S, disp, _ = mph
            dw = max(1, (S - 1).bit_length())
            D = pos
            for b in range(M): stream |= disp[b] << (D + b * dw)
            E = D + M * dw; ew = max(1, (2 * (len(rows) - 1) + 1).bit_length())
            for j, c in enumerate(mcodes): stream |= c << (E + j * ew)
            L.append(chunks_lean(f"{X}K{k}", stream))
            Ndefs.append(f"  | {k} => {len(rows)}")
            Rdefs.append(f"  | {k} => packedAt {X}K{k} (i*{rowlen}) {reclen}")
            if tips: Hdefs.append(f"  | {k} => {X}Hint (packedAt {X}K{k} (i*{rowlen}+{reclen}) {hw})")
            slot = f"((h/{M}+packedAt {X}K{k} ({D}+(h % {M})*{dw}) {dw}) % {S})"
            if mcodes: Idefs.append(f"  | {k} => (fun s => if s < {len(rows)} then 2*s else packedAt {X}K{k} ({E}+(s-{len(rows)})*{ew}) {ew}) {slot}")
            else: Idefs.append(f"  | {k} => 2*{slot}")
            continue
        M, S, disp, used = perfect_hash(keys)
        dw = max(1, (S - 1).bit_length())
        ew = max(1, (2 * (len(rows) - 1) + 1).bit_length())
        D = pos
        for b in range(M): stream |= disp[b] << (D + b * dw)
        E = D + M * dw
        for s, t in used.items(): stream |= codes[t] << (E + s * ew)
        L.append(chunks_lean(f"{X}K{k}", stream))
        Ndefs.append(f"  | {k} => {len(rows)}")
        Rdefs.append(f"  | {k} => packedAt {X}K{k} (i*{rowlen}) {reclen}")
        if tips: Hdefs.append(f"  | {k} => {X}Hint (packedAt {X}K{k} (i*{rowlen}+{reclen}) {hw})")
        Idefs.append(f"  | {k} => packedAt {X}K{k} ({E}+((h/{M}+packedAt {X}K{k} ({D}+(h % {M})*{dw}) {dw}) % {S})*{ew}) {ew}")
    if tips:
        L.append(f"def {X}Hint : Nat → Nat\n" + "\n".join(f"  | {i} => {hex(h)}" for i, h in enumerate(a.hints)) + "\n  | _ => 0")
    L.append(f"def {X}N (k : Nat) : Nat :=\n  match k with\n" + "\n".join(Ndefs) + "\n  | _ => 0")
    L.append(f"def {X}R (k i : Nat) : Nat :=\n  match k with\n" + "\n".join(Rdefs) + "\n  | _ => 0")
    if tips:
        L.append(f"def {X}H (k i : Nat) : Nat :=\n  match k with\n" + "\n".join(Hdefs) + "\n  | _ => 0")
    L.append(f"def {X}I (k h : Nat) : Nat :=\n  match k with\n" + "\n".join(Idefs) + "\n  | _ => 0")
    for nm, side in (("Pos", 0), ("Neg", 1)):
        lines = [f"def {X}{nm} : Nat → Bits"]
        for j in a.roots:
            col = sum(bit(pq[side], INPUTS[j]) << i for i, pq in enumerate(a.pairs))
            lines.append(f"  | {j} => {hex(col)}")
        lines.append("  | _ => 0")
        L.append("\n".join(lines))
    m = sum(1 << j for j in a.roots)
    H = f"{X}H" if tips else "(fun _ _ => 0)"
    L.append(f"def {X}Atlas : Atlas := ⟨{top},rawDecor {m} {X}Pos {X}Neg, {hex(a.T)}, {X}N, {X}R, {H}, {X}I⟩")
    return "\n".join(L)

def balanced(names):
    if len(names) == 1: return names[0]
    h = len(names) // 2
    return f"(concat {balanced(names[:h])} {balanced(names[h:])})"

def emit_blocks(X, a):
    out = []
    top = a.top
    for k in range(0, top + 1):
        n = len(a.levels.get(k, []))
        if n == 0: continue
        bs = []
        B = int(os.environ.get('BLOCK', '32'))
        for s in range(0, n, B):
            c = min(B, n - s)
            out.append(f"set_option maxRecDepth 32768 in\nset_option maxHeartbeats 0 in\ntheorem b{X}_{k}_{s} : Interval {X}Atlas {k} {s} {c} := block_range (n:={c}) (by decide +kernel)")
            bs.append(f"b{X}_{k}_{s}")
        out.append(f"theorem all{X}_{k} : Interval {X}Atlas {k} 0 {n} := {balanced(bs)}")
    cases = []
    for k in range(0, top + 1):
        if len(a.levels.get(k, [])) == 0: cases.append("  · exact False.elim (Nat.not_lt_zero i hi)")
        else: cases.append(f"  · exact all{X}_{k} i (by omega) hi")
    out.append(f"theorem all{X} : ∀ k ≤ {top}, ∀ i < count {X}Atlas k, checkRow {X}Atlas k i = true := by\n  intro k hk i hi\n  interval_cases k\n" + "\n".join(cases))
    return "\n".join(out)

def ess_rows(T, rootsIdx, nvars_rows):
    """for each root input j: (j, r, s) with T(r) != T(s), r,s differ only in bit j (other root vars arbitrary)."""
    res = []
    for j in rootsIdx:
        for r in range(512):
            if any((r >> v) & 1 for v in range(9) if v not in nvars_rows): continue
            s = r ^ (1 << j)
            if bit(r, T) != bit(s, T): res.append((j, r, s)); break
        else: return None
    return res

def bound_thm(X, a, tips):
    es = ess_rows(a.T, a.roots, a.roots)
    xs = ",".join(f"(inputs.getD {j} zero, {r}, {s})" for j, r, s in es)
    if tips:
        head = f"theorem bound{X} (cert : Complete {X}Atlas) (ss : ∀ v : Fin 6, Slice true (roots {X}Atlas) (target {X}Atlas) (neg ((roots {X}Atlas).getD v.val zero)) SB) : Lower true (roots {X}Atlas) (target {X}Atlas) {a.top + 1} := by"
        rd = "    · intro k i _ _; exact ss ⟨min ((tip " + X + "Atlas k i % 8)-1) 5,by omega⟩"
    else:
        head = f"theorem bound{X} (cert : Complete {X}Atlas) : Lower true (roots {X}Atlas) (target {X}Atlas) {a.top + 1} := by"
        rd = "    · intro k i _ hn; exact False.elim (hn rfl)"
    return (head + f"\n  have ready : Ready {X}Atlas (asRow {X}Pos) (asRow {X}Neg) := by\n    refine ⟨?_,raw_faithful _ _ _,?_⟩\n    · unfold properPairs; decide +kernel\n" + rd +
            f"\n  exact frozen ready cert (by decide +kernel) (by decide) [{xs}] (proper_of _ (by decide +kernel)) (by decide +kernel) (by decide +kernel)")

def edges_of(st):
    m = re.search(r'\(\[([0-9, ]+)\] : List ℕ\)', st)
    xs = [int(t) for t in m.group(1).split(',')]
    return [(xs[i], xs[i + 1]) for i in range(0, len(xs), 2)]

def fword(E, pi):
    """512-bit word of the edge function, vertex v read from input pi[v]."""
    w = 0
    for r in range(512):
        x = [(r >> pi[v]) & 1 for v in range(7)]
        if any(x[a] and x[b] for a, b in E): w |= 1 << r
    return w

def fix0(T, js):
    """T with inputs js set to 0."""
    w = 0
    for r in range(512):
        s = r
        for j in js: s &= ~(1 << j)
        if bit(s, T): w |= 1 << r
    return w

def mono_witness(E):
    import bic
    return bic.circuit(E)

def plan(E, m, verbose=False):
    """Find vertex order pi and atlases giving L7 = m-1."""
    deg = [sum(1 for e in E if v in e) for v in range(7)]
    iso = [v for v in range(7) if deg[v] == 0]
    act = [v for v in range(7) if deg[v] > 0]
    need = m - 1
    # option A: lift one vertex v (essential) from a base of the remaining active vertices
    cands = sorted(act, key=lambda v: -deg[v])
    tried = []
    best = None
    def cost(res):
        kind, a, sl = res
        return a.total + sum(x.total for x in sl)
    for nlift in (1, 2):
        import itertools
        for lift in itertools.combinations(cands, nlift):
            base = [v for v in act if v not in lift]
            # base vertices must stay essential after deleting lift vertices (non-isolated in G - lift)
            E2 = [e for e in E if not (set(e) & set(lift))]
            ess = sorted(set(v for e in E2 for v in e))
            extra = [v for v in base if v not in ess]
            base = ess
            if len(base) > 6 or len(base) < 2: continue
            order = base + list(lift) + extra + iso
            pi = [0] * 7
            for i, v in enumerate(order): pi[v] = i
            T = fword(E, pi)
            nb = len(base)
            G = fix0(T, range(nb, 9))
            target_L = need - nlift
            log('try lift', lift, 'base', base, 'need L', target_L)
            try: res = build_base(G, nb, target_L, verbose, perslice=os.environ.get('PERSLICE') == '1')
            except (Fail, IndexError, AssertionError) as e: log('base error', repr(e)[:80]); res = None
            if res:
                cand = (pi, order, nb, nlift, T, G, res)
                if not os.environ.get('BEST'): return cand
                log('plan ok, rows', cost(res))
                if best is None or cost(res) < cost(best[6]): best = cand
            tried.append(lift)
    if best: return best
    raise Fail('no plan')

def mirror_of(G, roots):
    """disjoint transpositions of roots that fix G (greedy)."""
    out = []; used = set()
    for i in roots:
        for j in roots:
            if j <= i or i in used or j in used: continue
            if swapw(G, [(i, j)]) == G:
                out.append((i, j)); used |= {i, j}
    return out

def build_base(G, nb, L, verbose, perslice=False):
    roots = list(range(nb))
    if nb <= 5:
        mir = mirror_of(G, roots) if os.environ.get('MIRROR') == '1' else []
        a = Atlas(roots, G, L - 1, verbose=verbose, mirror=mir)
        if not a.ok: log('base fail', a.why); return None
        a.mirror = mir
        return ('direct', a, [])
    # 6 roots: slices j -> 5-input atlases with uniform bound SB
    sl = []
    smask = []
    def ess_in(W, rs):
        return [r for r in rs if any(bit(x, W) != bit(x ^ (1 << r), W) for x in range(512))]
    for j in range(6):
        Gj = fix0(G, [j])
        rj = ess_in(Gj, [r for r in roots if r != j])
        smask.append((1 << j) | sum(1 << r for r in roots if r != j and r not in rj))
        best = exact(rj, Gj, 2, 12)
        if best is None: return None
        sl.append(best[0])
    SB = list(sl) if perslice else min(sl)
    log('slice bounds', sl, 'SB', SB)
    slices = []
    for j in range(6):
        Gj = fix0(G, [j]); rj = ess_in(Gj, [r for r in roots if r != j])
        aj = Atlas(rj, Gj, (SB[j] if perslice else SB) - 1)
        aj.zmask = smask[j]
        assert aj.ok
        slices.append(aj)
    mir = mirror_of(G, roots) if os.environ.get('MIRROR') == '1' else []
    if mir: log('mirror', mir)
    a = Atlas(roots, G, L - 1, SB=SB, verbose=verbose, mirror=mir)
    if not a.ok: log('base6 fail', a.why); return None
    a.mirror = mir
    return ('tips', a, slices)

import itertools
PRE = os.environ.get('PRESOLVED', os.path.join(HERE, '..', '..', 'cache', 'notgate'))

def _enc(o):
    if isinstance(o, Atlas): return {'A': _enc(o.__dict__)}
    if isinstance(o, tuple): return {'t': [_enc(x) for x in o]}
    if isinstance(o, list): return [_enc(x) for x in o]
    if isinstance(o, dict): return {'d': [[_enc(k), _enc(v)] for k, v in o.items()]}
    if isinstance(o, int) and not isinstance(o, bool) and abs(o) >= 1 << 53: return {'i': hex(o)}
    return o
def _dec(o):
    if isinstance(o, list): return [_dec(x) for x in o]
    if isinstance(o, dict):
        if 'A' in o:
            a = Atlas.__new__(Atlas); a.__dict__.update(_dec(o['A'])); return a
        if 't' in o: return tuple(_dec(x) for x in o['t'])
        if 'i' in o: return int(o['i'], 16)
        if 'd' in o: return {_dec(k): _dec(v) for k, v in o['d']}
    return o
import gzip
def save_sol(p, sol):
    with gzip.open(p + '.tmp', 'wt') as f: json.dump(_enc(sol), f)
    os.replace(p + '.tmp', p)
def load_sol(p):
    with gzip.open(p, 'rt') as f: return _dec(json.load(f))

def canon(E):
    """canonical key of the graph on 7 vertices + perm (perm[v] = canonical label of v)."""
    best = None
    for p in itertools.permutations(range(7)):
        k = tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in E))
        if best is None or k < best[0]: best = (k, p)
    return "_".join(f"{a}-{b}" for a, b in best[0]), best[1]

def solve(E):
    m, mg = mono_witness(E)
    log('edges', len(E), 'monotone size', m)
    pi, order, nb, nlift, T, G, res = plan(E, m, verbose=True)
    return dict(m=m, order=order, nb=nb, nlift=nlift, res=res)

def solve_cached(E):
    key, perm = canon(E)
    p = os.path.join(PRE, key + '.json.gz')
    if not os.path.exists(p) and os.path.exists(os.path.join(PRE, key + '.pkl')): p = os.path.join(PRE, key + '.pkl')
    if os.path.exists(p) and p.endswith('.json.gz'):
        sol = load_sol(p); log('presolved hit', key)
    elif os.path.exists(p) and os.environ.get('ALLOW_PICKLE') == '1':
        import pickle; sol = pickle.load(open(p, 'rb')); log('presolved hit (pickle)', key)
        if sol.get('fail'): raise Fail('presolved: ' + sol['fail'])
    else:
        CE = [(perm[a], perm[b]) for a, b in E]
        sol = solve(CE)
    inv = [0] * 7
    for v in range(7): inv[perm[v]] = v
    order = [inv[c] for c in sol['order']]   # canonical vertex -> posted vertex
    return sol, order

def presolve(CE):
    key, perm = canon(CE)
    p = os.path.join(PRE, key + '.json.gz')
    if os.path.exists(p): return key, 'exists'
    E = [(perm[a], perm[b]) for a, b in CE]
    try:
        sol = solve(E)
    except Exception as e:
        sol = dict(fail=repr(e)[:120])
    os.makedirs(PRE, exist_ok=True)
    save_sol(p, sol)
    return key, sol.get('fail', 'ok')

def main():
    gid, outp = sys.argv[1], sys.argv[2]
    g = {x['id']: x for x in json.load(open(GAPS))['gaps']}[gid]
    emit(gid, g['statement'], outp)

def emit(gid, st, outp):
    E = edges_of(st)
    sol, order = solve_cached(E)
    m, mg = mono_witness(E)
    assert m == sol['m'], (m, sol['m'])
    nb, nlift = sol['nb'], sol['nlift']
    kind, base, slices = sol['res']
    pi = [0] * 7
    for i, v in enumerate(order): pi[v] = i
    T = fword(E, pi)
    G = fix0(T, range(nb, 9))
    assert G == base.T, 'relabel mismatch'
    M = gid.replace('-', '_')
    model = open(os.path.join(HERE, 'model.tpl')).read()
    model = model.replace('L_meta_10856', M)
    model = model.replace('poolCut true d 7 k cs.length pool ws', 'poolCut true d SB k cs.length pool ws')
    model = model.replace('(neg ((roots g).getD (min ((tip g k i % 8)-1) 5) zero)) 7', '(neg ((roots g).getD (min ((tip g k i % 8)-1) 5) zero)) SB')
    mir = getattr(base, 'mirror', []) or []
    model = model.replace('def mirrorSteps : List Move := [swapRows 48,swapRows 33,swapRows 84]', 'def mirrorSteps : List Move := [' + ','.join(f'swapRows {min(i, j) | (max(i, j) << 4)}' for i, j in mir) + ']')
    SB = base.SB if kind == 'tips' else 7
    per = isinstance(SB, list)
    if per:
        model = model.replace('poolCut true d SB k cs.length pool ws', 'poolCut true d (SBf j) k cs.length pool ws')
        model = model.replace('(neg ((roots g).getD (min ((tip g k i % 8)-1) 5) zero)) SB', '(neg ((roots g).getD (min ((tip g k i % 8)-1) 5) zero)) (SBf (min ((tip g k i % 8)-1) 5))')
        model = model.replace('def tips (raw : List Sig)', f'def SBf (j : Nat) : Nat := {SB}.getD j 0\n\ndef tips (raw : List Sig)', 1)
    else:
        # SB must be defined before deadTest: put it right after the opening of the second namespace
        model = model.replace('def tips (raw : List Sig)', f'def SB : Nat := {SB}\n\ndef tips (raw : List Sig)', 1)
    hdr_old = model[:model.index('namespace')]
    hdr = ("import Mathlib\nimport PEqualNP.Defs\n\n"
           "-- The signed live-wire search, its checker and the input-fixing lift are copied from the merged\n"
           "-- L_meta_10856 (same repository, Apache-2.0), which follows L_meta_8453 and L_meta_1667.\n"
           "-- The search tables below were regenerated for this graph.\n\n")
    model = hdr + model[model.index('namespace'):]
    parts = [model]
    names = []
    atl = []
    if kind == 'tips':
        for j, aj in enumerate(slices): atl.append((f"s{j}", aj, False))
    atl.append(("gb", base, kind == 'tips'))
    for X, a, tips in atl:
        parts.append(f"namespace PEqualNP.Outside.{M}\nopen PEqualNP.Outside.{M}.Model\n" + emit_atlas(X, a) + f"\nend PEqualNP.Outside.{M}")
    parts.append(f"namespace PEqualNP.Outside.{M}\nopen PEqualNP.Outside.{M}.Model PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity")
    for X, a, tips in atl:
        parts.append(emit_blocks(X, a))
    parts.append("def Complete (g : Atlas) := ∀ k ≤ top g, ∀ i < count g k, checkRow g k i = true\n" + FROZEN)
    for X, a, tips in atl:
        bt = bound_thm(X, a, tips)
        if per: bt = bt.replace('getD v.val zero)) SB)', 'getD v.val zero)) (SBf v.val))')
        parts.append(bt)
    # full roots: vertex v read from input pi[v]
    fullRoots = "[" + ",".join(f"inputs.getD {pi[v]} zero" for v in range(7)) + "]"
    lifted = list(range(nb, 7))   # inputs fixed by the lift
    Zmask = sum(1 << j for j in lifted)
    xs = []
    for j in range(nb, nb + nlift):
        for r in range(512):
            if any((r >> v) & 1 for v in range(7, 9)): continue
            s = r ^ (1 << j)
            if bit(r, T) != bit(s, T): xs.append((j, r, s)); break
    assert len(xs) == nlift
    xsl = "[" + ",".join(f"(inputs.getD {j} zero,{r},{s})" for j, r, s in xs) + "]"
    Lb = base.top + 1
    certs = " ".join(f"(cert{X} : Complete {X}Atlas)" for X, _, _ in atl)
    fb = [f"def fullRoots : List Sig := {fullRoots}", f"def fullWord : Sig := {hex(T)}",
          f"theorem fullBound {certs} : Lower true fullRoots fullWord {m - 1} := by"]
    if kind == 'tips':
        for j in range(6):
            zj = slices[j].zmask
            fb.append(f"  have s{j} : Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD {j} zero)) " + ("(SBf " + str(j) + ")" if per else "SB") + " :=\n"
                      f"    slice_correct (ms:=fixRows {zj} 0) (by decide +kernel) (by decide +kernel) (proper_of _ (by decide +kernel)) (bounds{j} certs{j})")
        fb.append("  have allCuts : ∀ v : Fin 6, Slice true (roots gbAtlas) (target gbAtlas) (neg ((roots gbAtlas).getD v.val zero)) " + ("(SBf v.val)" if per else "SB") + " := by\n    intro v\n    fin_cases v\n" +
                  "\n".join(f"    · exact s{j}" for j in range(6)))
        fb.append("  have low := boundgb certgb allCuts")
    else:
        fb.append("  have low := boundgb certgb")
    fb.append(f"  have lift := lift_ok (u:=true) (ms:=fixRows {Zmask} 0) (raw:=fullRoots) (T:=fullWord) (xs:={xsl}) (by decide +kernel) (proper_of _ (by decide +kernel)) (proper_of _ (by decide +kernel)) low")
    fb.append(f"  have hc : ((({xsl} : List (Sig × Row × Row)).map Prod.fst).toFinset.card) = {nlift} := by decide +kernel")
    fb.append("  rw [hc] at lift\n  exact lift")
    parts.append("\n".join(fb))
    # posted / eval / solve
    i0 = st.index('decide (∃ i <')
    j0 = st.index(') → ∃ (gates')
    dec = st[i0:j0]
    circ = ",".join(f"⟨.{o},[{a},{b}]⟩" for o, (a, b) in mg)
    parts.append(TAIL.format(dec=dec, m=m, m1=m - 1, circ=circ, out=7 + m - 1, st=st, M=M,
                             certs=" ".join(f"all{X}" for X, _, _ in atl)))
    open(outp, 'w').write("\n".join(parts) + "\n")
    log('wrote', outp, os.path.getsize(outp), 'bytes; base', kind, 'rows', base.total, 'L', Lb, 'm', m)

FROZEN = '''theorem frozen {g : Atlas} {p n} (ready : Ready g p n) (complete : Complete g)
    (atRoot : vals g (top g) 0 = roots g) (row : 0 < count g (top g))
    (xs : List (Sig × Row × Row)) (pr : proper (target g))
    (test : checkEssential (target g) (roots g) xs=true) (names : xs.map Prod.fst=roots g) :
    Lower true (roots g) (target g) (top g+1) := by
  apply lower_impossible pr (essential_plain test).1 (essential_plain test).2
  · intro a ha
    exact essential_ok test a (List.mem_toFinset.mpr (names ▸ ha))
  · rw [←atRoot]
    exact checked ready _ complete 0 row
'''

TAIL = '''def posted (x : Fin 7 → Bool) := {dec}
def sample7 (r : Row) (i : Fin 7) := bit r (fullRoots.getD i.val zero)
theorem table7 : ∀ r, posted (sample7 r) = bit r fullWord := by decide +kernel
theorem raw7 : List.ofFn (fun i : Fin 7 => fullRoots.getD i.val zero) = fullRoots := by decide +kernel
theorem eval7 (gs : List Gate) (o : Nat) (legal : ∀ g ∈ gs, g.op ∈ ({{GateOp.and,GateOp.or,GateOp.not}} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = posted x) : (execute gs fullRoots).getD o zero=fullWord := by
  apply bit_ext
  intro r
  have e : List.ofFn (sample7 r) = fullRoots.map (bit r) := by rw [←raw7,List.map_ofFn]; rfl
  rw [←bRead,exeBits gs r fullRoots (fun g hg => (legal g hg).1),←e]
  exact (h (sample7 r)).trans (table7 r)
theorem binaryLower (low : Lower true fullRoots fullWord {m1})
    (gs : List Gate) (o : Nat) (legal : ∀ g ∈ gs, g.op ∈ ({{GateOp.and,GateOp.or,GateOp.not}} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x)=posted x) : {m1} ≤ gs.countP (fun g => !isNot g) := by
  have pg : proper fullWord := proper_of _ (by decide +kernel)
  have out := getRep (u:=true) (execute gs fullRoots) o
  rw [eval7 gs o legal h] at out
  unfold PEqualNP.Outside.{M}.Model.Repr at out
  rw [nrm_id (by decide +kernel : bit 0 fullWord=false)] at out
  obtain ⟨k,S,hk,run,sub⟩ := extractPlan gs fullRoots legal (by simp) pg (out.resolve_right (fun h => h pg))
  rw [nrm_map (by decide +kernel : fullRoots.all plainWord=true)] at sub
  have rr := list_run run S.toList (Finset.nodup_toList _) (Finset.toList_toFinset _)
  have supplied : supply true (fullRoots.map observe) (S.toList.map observe) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact Or.inl (List.mem_map_of_mem (sub a (Finset.mem_toList.mp ha)))
  obtain ⟨q,B,hr,hit,hq⟩ := contraction (observe_proper pg) rr _ Reach.start supplied
  have bound := low q B hr hit
  omega

def mono : List Gate := [{circ}]
theorem monoShape : ∀ g ∈ mono, (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2 := by simp [mono]
theorem monoEval : ∀ x, Circuit.eval ⟨mono,{out}⟩ (List.ofFn x)=posted x := by decide +kernel
theorem solve (low : Lower true fullRoots fullWord {m1}) : {st} := by
  intro gs o legal _ correct
  by_cases clean : ∀ g ∈ gs, g.op ≠ GateOp.not
  · refine ⟨gs,o,?_,Nat.le_refl _,correct⟩
    intro g hg
    obtain ⟨op,len⟩ := legal g hg
    exact ⟨op.elim Or.inl (fun h => Or.inr (h.resolve_right (clean g hg))),len⟩
  · push Not at clean
    obtain ⟨a,ha,hop⟩ := clean
    have lo := binaryLower low gs o (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using legal) correct
    have less : gs.countP (fun g => !isNot g) < gs.length := by
      by_contra! bad
      have e := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length bad) a ha
      simp [isNot,hop] at e
    exact ⟨mono,{out},monoShape,by change {m} ≤ gs.length; omega,monoEval⟩
end PEqualNP.Outside.{M}

open PEqualNP.Outside.{M} in
theorem PEqualNP.Outside.{M} : {st} :=
  solve (fullBound {certs})'''

def synth_statement(E):
    """one-NOT positive statement for edge list E, built from any posted one-NOT positive (site edge order: by larger endpoint)."""
    d = json.load(open(GAPS))
    st = next(x['statement'] for x in d['gaps'] if 'GateOp.not → i = j' in x.get('statement', '') and not x['statement'].lstrip().startswith('¬'))
    old = re.search(r'\(\[([0-9, ]+)\] : List ℕ\)', st).group(1)
    es = sorted((tuple(sorted(e)) for e in E), key=lambda e: (e[1], e[0]))
    return st.replace(old, ", ".join(f"{a}, {b}" for a, b in es))

def presolve_list(path, lo=0, hi=10**9):
    rows = []
    for line in open(path):
        if line.startswith('#') or not line.strip(): continue
        t = line.split()
        rows.append((int(t[0]), [tuple(map(int, e.split('-'))) for e in t[1:]]))
    rows.sort(key=lambda r: r[0])
    for idx, (ne, E) in enumerate(rows[lo:hi], lo):
        t0 = time.time()
        key, res = presolve(E)
        if res == 'ok':
            try:
                emit('L-meta-PRE', synth_statement(E), os.path.join(PRE, key + '.lean'))
            except Exception as e:
                res = 'emitfail ' + repr(e)[:80]
        print(idx, ne, key, res, int(time.time() - t0), 's', flush=True)

if __name__ == '__main__':
    if sys.argv[1] == '--presolve':
        presolve_list(sys.argv[2], *map(int, sys.argv[3:5]))
    else:
        main()
