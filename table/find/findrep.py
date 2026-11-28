"""FIND family, form RepSizeAtMost (fun u v : Fin N => Nat.testBit 0x.. (N * u.val + v.val)) B.
usage: findrep.py <gaps.json> <L-meta-ID> <out.lean> [secs]   exit 0 = file written (gates <= bound), 3 = bound missed, 4 = other shape."""
import json, sys, re, random, itertools, collections, time, os
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
def parse(st):
    m = re.search(r'RepSizeAtMost \(fun \(?u v : Fin \(?(\d+)[^=]*=> Nat\.testBit \(?(0x[0-9a-fA-F]+|\d+)[^)]*\)? \(\(?(\d+)[^*]*\* u\.val \+ v\.val\)\) \(?(\d+)', st)
    if not m: return None
    n = int(m.group(1)); t = int(m.group(2), 0); assert int(m.group(3)) == n
    return n, t, int(m.group(4)), m.group(2)
def greedy(targets, n, rnd, eps):
    sig = [frozenset([i]) for i in range(n)]
    T = [frozenset(t) for t in targets]; cov = [set(t) for t in targets]; ops = []
    while True:
        cnt = collections.Counter()
        for t in cov:
            for p in itertools.combinations(sorted(t), 2): cnt[p] += 1
        if not cnt: break
        m = max(cnt.values())
        if m < 2: break
        lo = max(2, m - 1) if (eps and rnd.random() < eps) else m
        a, b = rnd.choice([p for p, c in cnt.items() if c >= lo])
        s = sig[a] | sig[b]; k = len(sig); sig.append(s); ops.append((k, a, b))
        for i, t in enumerate(cov):
            if s <= T[i]:
                sub = [x for x in t if sig[x] <= s]
                if len(sub) >= 2:
                    for x in sub: t.discard(x)
                    t.add(k)
    return ops, cov
def build(n, A, tr, seed, eps):
    """gates as (isOr, a, b); wires: row u = u, column v = n+v, gate j = 2n+j. returns (gates, outputwire)"""
    targets = [frozenset(u for u in range(n) if A[u][v]) for v in range(n)] if tr else [frozenset(v for v in range(n) if A[u][v]) for u in range(n)]
    ops, cov = greedy(targets, n, random.Random(seed), eps)
    base = 0 if tr else n; other = n if tr else 0
    gates = []; wire = {i: base + i for i in range(n)}
    def add(o, a, b): gates.append((o, a, b)); return 2 * n + len(gates) - 1
    for k, a, b in ops: wire[k] = add(True, wire[a], wire[b])
    terms = []
    for i, t in enumerate(cov):
        if not t: continue
        ws = [wire[x] for x in sorted(t)]; w = ws[0]
        for x in ws[1:]: w = add(True, w, x)
        terms.append(add(False, other + i, w))
    w = terms[0]
    for x in terms[1:]: w = add(True, w, x)
    return gates, w
def job(a):
    n, A, tr, s0, secs = a
    t0 = time.time(); best = None; s = s0
    while time.time() - t0 < secs:
        g = build(n, A, tr, s, 0.3 if s % 2 else 0.0)
        if best is None or len(g[0]) < len(best[0]): best = g
        s += 4
    return best
def check(n, tab, gates, out):
    W = []
    for u in range(n): W.append(sum(1 << (n * u + v) for v in range(n)))
    for v in range(n): W.append(sum(1 << (n * u + v) for u in range(n)))
    for o, a, b in gates: W.append(W[a] | W[b] if o else W[a] & W[b])
    return W[out] == tab and all(a < 2 * n + j and b < 2 * n + j for j, (o, a, b) in enumerate(gates))
def lean(gid, n, tab, hx, bound, gates, out):
    name = gid.replace('-', '_'); R = n * n
    raw = [sum(1 << (n * u + v) for v in range(n)) for u in range(n)] + [sum(1 << (n * u + v) for u in range(n)) for v in range(n)]
    L = open(os.path.join(HERE, 'hcs_lemmas.txt')).read()
    codes = ',\n'.join('  (%s, %d, %d)' % ('true' if o else 'false', a, b) for o, a, b in gates)
    fn = f'(fun u v : Fin {n} => Nat.testBit {hx} ({n} * u.val + v.val))'
    return f'''import PEqualNP.Defs

namespace PEqualNP.Outside.{name}

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

{L}
open PEqualNP.Represents

def asGate (t : Bool × Nat × Nat) : Gate :=
  ⟨if t.1 then .or else .and, [t.2.1,t.2.2]⟩

def codes : List (Bool × Nat × Nat) := [
{codes}]
def circuit : Circuit := ⟨codes.map asGate, {out}⟩
def raw : List (BitVec {R}) := [
{chr(10).join('  ' + hex(w) + (',' if i < 2 * n - 1 else ']') for i, w in enumerate(raw))}
def table : BitVec {R} := {hex(tab)}

theorem mono : Monotone2 circuit := by
  intro g hg
  obtain ⟨⟨b,i,j⟩, _, rfl⟩ := List.mem_map.mp (show g ∈ codes.map asGate from hg)
  cases b <;> simp [asGate]

theorem fan : FanInTwo circuit := by
  intro g hg
  obtain ⟨ho,hl⟩ := mono g hg
  refine ⟨?_,hl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho ⊢
  tauto

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem raw_spec : ∀ u v : Fin {n},
    (raw.map fun w => w.getLsbD ({n} * u.val + v.val)) = oneEach u v := by
  decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem calculated : (circuit.gates.foldl hcsStep raw).getD circuit.output 0 = table := by
  decide +kernel

theorem target_spec : ∀ u v : Fin {n}, table.getLsbD ({n}*u.val + v.val) = Nat.testBit {hx} ({n}*u.val+v.val) := by
  decide +kernel

end PEqualNP.Outside.{name}

open PEqualNP.Outside.{name}

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.{name} : PEqualNP.Represents.RepSizeAtMost {fn} {bound} := by
  refine ⟨circuit, mono, by decide +kernel, ?_⟩
  intro u v
  let r := {n} * u.val + v.val
  have hr : r < {R} := by dsimp [r]; omega
  have hbits := hcsFoldBits raw ⟨r,hr⟩ circuit.gates fan
  change (circuit.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (PEqualNP.Represents.oneEach u v)).getD circuit.output false = _
  rw [← raw_spec u v, ← hbits, ← hcsGetDBit, calculated]
  exact target_spec u v
'''
if __name__ == '__main__':
    gp, gid, outp = sys.argv[1:4]; secs = float(sys.argv[4]) if len(sys.argv) > 4 else 45
    st = next(x['statement'] for x in json.load(open(gp))['gaps'] if x['id'] == gid)
    p = parse(st)
    if not p: print('other shape'); sys.exit(4)
    n, tab, bound, hx = p
    A = [[tab >> (n * u + v) & 1 for v in range(n)] for u in range(n)]
    with Pool(4) as pool: res = pool.map(job, [(n, A, tr, s0, secs) for tr in (False, True) for s0 in (0, 1)] + [(n, A, tr, s0, secs) for tr in (False, True) for s0 in (2, 3)], chunksize=1)
    gates, out = min(res, key=lambda g: len(g[0]))
    assert check(n, tab, gates, out)
    print(gid, 'n', n, 'bound', bound, 'gates', len(gates))
    if len(gates) > bound: sys.exit(3)
    open(outp, 'w').write(lean(gid, n, tab, hx, bound, gates, out))
