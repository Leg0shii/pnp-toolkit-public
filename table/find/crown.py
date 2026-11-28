"""Crown on n = r*c a side (A u v = (u != v)) represented with 3rc + 2(r+c) - 9 AND/OR gates:
z_u = x_u OR y_u, then threshold-2 of z via row ORs / column ORs. Also emits the Lean proof (template or final).
usage: crown.py <r> <c> <out.lean> [NAME] [STATEMENT]   (without NAME/STATEMENT the placeholders stay)"""
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
def t2(ws, add):
    p = ws[0]; terms = []
    for i in range(1, len(ws)):
        terms.append(add(False, p, ws[i]))
        if i < len(ws) - 1: p = add(True, p, ws[i])
    w = terms[0]
    for x in terms[1:]: w = add(True, w, x)
    return w
def build(r, c):
    n = r * c; gates = []
    def add(o, a, b): gates.append((o, a, b)); return 2 * n + len(gates) - 1
    z = [add(True, u, n + u) for u in range(n)]
    def orl(ws):
        w = ws[0]
        for x in ws[1:]: w = add(True, w, x)
        return w
    R = [orl([z[a * c + b] for b in range(c)]) for a in range(r)]
    C = [orl([z[a * c + b] for a in range(r)]) for b in range(c)]
    if r == 1: out = t2(C, add)
    elif c == 1: out = t2(R, add)
    else: out = add(True, t2(R, add), t2(C, add))
    return gates, out
def check(n, gates, out):
    W = [sum(1 << (n * u + v) for v in range(n)) for u in range(n)] + [sum(1 << (n * u + v) for u in range(n)) for v in range(n)]
    for o, a, b in gates: W.append(W[a] | W[b] if o else W[a] & W[b])
    tab = sum(1 << (n * u + v) for u in range(n) for v in range(n) if u != v)
    assert W[out] == tab
    return W[:2 * n], tab
def lean(n, gates, out, raw, tab, name='NAME', st='STATEMENT'):
    R = n * n; L = open(os.path.join(HERE, 'hcs_lemmas.txt')).read()
    codes = ',\n'.join('  (%s, %d, %d)' % ('true' if o else 'false', a, b) for o, a, b in gates)
    raws = ',\n'.join('  ' + hex(w) for w in raw)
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
{raws}]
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

theorem rep_table (u v : Fin {n}) : circuit.eval (oneEach u v) = table.getLsbD ({n} * u.val + v.val) := by
  have hr : {n} * u.val + v.val < {R} := by have := u.isLt; have := v.isLt; omega
  have hbits := hcsFoldBits raw ⟨_, hr⟩ circuit.gates fan
  change (circuit.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (oneEach u v)).getD circuit.output false = _
  rw [← raw_spec u v, ← hbits, ← hcsGetDBit, calculated]

end PEqualNP.Outside.{name}

open PEqualNP.Outside.{name} in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.{name} : {st} := by
  refine ⟨circuit, mono, by decide, ?_⟩
  intro u v
  rw [rep_table u v]
  revert u v
  decide +kernel
'''
if __name__ == '__main__':
    r, c, outp = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    n = r * c; gates, out = build(r, c); raw, tab = check(n, gates, out)
    print('crown', n, 'gates', len(gates), 'formula', 3 * r * c + 2 * (r + c) - 9)
    a = sys.argv[4:6] if len(sys.argv) > 5 else []
    open(outp, 'w').write(lean(n, gates, out, raw, tab, *a))

# ---- general "at least two" builder: prefix (3k-5), incomplete grid, or pair-merge (T2(k-1)+3)
from functools import lru_cache
@lru_cache(None)
def t2cost(k):
    if k == 2: return (1, ('pre',))
    best = (3 * k - 5, ('pre',))
    c1 = t2cost(k - 1)[0] + 3
    if c1 < best[0]: best = (c1, ('pair',))
    for r in range(2, k):
        c = -(-k // r)
        if c < 2 or r > c: continue
        rows = [min(c, k - a * c) for a in range(r)]
        if min(rows) < 1: continue
        cols = [sum(1 for a in range(r) if a * c + b < k) for b in range(c)]
        cost = sum(x - 1 for x in rows) + sum(x - 1 for x in cols) + t2cost(r)[0] + t2cost(c)[0] + 1
        if cost < best[0]: best = (cost, ('grid', r, c))
    return best
def t2gen(ws, add):
    k = len(ws)
    def orl(xs):
        w = xs[0]
        for x in xs[1:]: w = add(True, w, x)
        return w
    how = t2cost(k)[1]
    if how[0] == 'pre': return t2(ws, add)
    if how[0] == 'pair':
        a = add(False, ws[0], ws[1]); o = add(True, ws[0], ws[1])
        return add(True, a, t2gen([o] + ws[2:], add))
    _, r, c = how
    R = [orl(ws[a * c:(a + 1) * c]) for a in range(r)]
    C = [orl([ws[a * c + b] for a in range(r) if a * c + b < k]) for b in range(c)]
    return add(True, t2gen(R, add), t2gen(C, add))
def build2(n):
    gates = []
    def add(o, a, b): gates.append((o, a, b)); return 2 * n + len(gates) - 1
    z = [add(True, u, n + u) for u in range(n)]
    return gates, t2gen(z, add)
