"""findmaj.py <gaps.json> <ID> <out.lean> [secs]  threshold 'at least K of N' circuits. exit 0 written, 3 bound missed, 4 other shape.
   direct: findmaj.py - <ID> <out.lean> N K B"""
import sys, re, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import netlib
PAT = re.compile(r'^\(?PEqualNP\.MetaComplexity\.HasCircuitSize (\d+) \(fun x : Fin (\d+) → Bool => decide \((\d+) ≤ \(List\.ofFn x\)\.count true\)\) (\d+)\)?$')
LIB = {}
def parse(st):
    m = PAT.match((st or '').strip())
    return (int(m.group(1)), int(m.group(3)), int(m.group(4))) if m and m.group(1) == m.group(2) else None
def load():
    p = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'lib.json')
    if os.path.exists(p):
        for k, v in json.load(open(p)).items():
            n, kk = map(int, k.split(',')); LIB[n, kk] = ([tuple(g) for g in v[0]], v[1])
def best(n, k):
    c = []
    if (n, k) in LIB: c.append(LIB[n, k])
    if n in netlib.NETS: c.append(netlib.circuit(n, k))
    c = [(g, o) for g, o in c if netlib.check(n, k, g, o)]
    return min(c, key=lambda t: len(t[0])) if c else None
def lean(mod, n, k, B, gates, out, stmt):
    gl = ', '.join('⟨.%s, [%d, %d]⟩' % ('or' if o else 'and', a, b) for o, a, b in gates)
    rf = ' | '.join(['rfl'] * len(gates))
    return f'''import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.{mod}_aux

def circ : Circuit := ⟨[{gl}], {out}⟩

end PEqualNP.Outside.{mod}_aux

open PEqualNP.Outside.{mod}_aux

theorem PEqualNP.Outside.{mod} : {stmt} := by
  refine ⟨circ, ?_, by decide, ?_⟩
  · intro g hg
    simp [circ, List.mem_cons, List.not_mem_nil] at hg
    rcases hg with {rf} <;> simp
  · decide +kernel
'''
if __name__ == '__main__':
    load(); src, ID, outp = sys.argv[1:4]; mod = ID.replace('-', '_')
    if src == '-':
        n, k, B = map(int, sys.argv[4:7]); stmt = f'PEqualNP.MetaComplexity.HasCircuitSize {n} (fun x : Fin {n} → Bool => decide ({k} ≤ (List.ofFn x).count true)) {B}'
    else:
        g = json.load(open(src)); G = g['gaps']; it = G.values() if isinstance(G, dict) else G
        x = next((y for y in it if y.get('id') == ID), None)
        stmt = ((x or {}).get('lean_statement') or (x or {}).get('statement') or '').strip(); m = PAT.match(stmt)
        if not m or m.group(1) != m.group(2): print(ID, 'other shape'); sys.exit(4)
        n, k, B = int(m.group(1)), int(m.group(3)), int(m.group(4))
    if n > 9: print(ID, 'n too big for decide', n); sys.exit(4)
    r = best(n, k)
    if not r: print(ID, 'no circuit for', n, k); sys.exit(4)
    gates, out = r
    if len(gates) > B: print(ID, 'maj', n, k, 'bound', B, 'gates', len(gates)); sys.exit(3)
    open(outp, 'w').write(lean(mod, n, k, B, gates, out, stmt)); print(ID, 'maj', n, k, 'bound', B, 'gates', len(gates), 'written')
