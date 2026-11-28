"""FIND family, 10-bit form: HasCircuitSize 10 (adjFun (k:=5) (l:=5) (fun u v : Fin (2^5) => Nat.testBit (EXPR) (32*u.val+v.val))) B.
usage: findadj.py <gaps.json> <L-meta-ID> <out.lean> [secs]   exit 0 written, 3 bound missed, 4 other shape."""
import json, sys, re, os
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from findrep import job
def parse(st):
    if 'adjFun' not in st or 'HasCircuitSize' not in st: return None
    m = re.search(r'Nat\.testBit \((.*)\) \(\(?32[^*]*\* u\.val \+ v\.val\)\)\) \(?(\d+)', st)
    if not m or not re.search(r'HasCircuitSize \(?10\b', st) or len(re.findall(r'Fin \(\(?2[^^]*\^ \(?5', st)) < 1: return None
    e = re.sub(r'\((0x[0-9a-fA-F]+|\d+) : ℕ\)', r'\1', m.group(1)).replace('^', '**')
    if not re.fullmatch(r'[0-9a-fA-Fx+* ()]+', e): return None
    return eval(e, {'__builtins__': {}}), int(m.group(2))
def decoder(bits, nots, add):
    """bits: 5 input wires (LSB first), nots: their negations. returns 32 wires, wire[u] true iff value == u. 48 ANDs."""
    lit = lambda j, b: bits[j] if b else nots[j]
    lo = [add(0, lit(0, a & 1), lit(1, a >> 1 & 1)) for a in range(4)]
    mi = [add(0, lit(2, a & 1), lit(3, a >> 1 & 1)) for a in range(4)]
    hi = [add(0, mi[a & 3], lit(4, a >> 2 & 1)) for a in range(8)]
    return [add(0, lo[u & 3], hi[u >> 2]) for u in range(32)]
def build(tab, secs):
    n = 32
    A = [[tab >> (n * u + v) & 1 for v in range(n)] for u in range(n)]
    with Pool(4) as pool: res = pool.map(job, [(n, A, tr, s0, secs) for tr in (False, True) for s0 in (0, 1, 2, 3)], chunksize=1)
    rep, rout = min(res, key=lambda g: len(g[0]))
    ins = []
    def add(k, a, b): ins.append((k, a, b)); return 10 + len(ins) - 1
    nots = [add(2, j, j) for j in range(10)]
    du = decoder(list(range(5)), nots[:5], add); dv = decoder(list(range(5, 10)), nots[5:], add)
    wm = {u: du[u] for u in range(32)}; wm.update({32 + v: dv[v] for v in range(32)})
    for j, (o, a, b) in enumerate(rep): wm[64 + j] = add(1 if o else 0, wm[a], wm[b])
    return ins, wm[rout]
def table(ins, out):
    M = (1 << 1024) - 1
    W = [sum(1 << r for r in range(1024) if r >> j & 1) for j in range(10)]
    for k, a, b in ins: W.append(W[a] & W[b] if k == 0 else W[a] | W[b] if k == 1 else M & ~W[a])
    return W[out]
def lean(gid, st, bound, ins, out, T):
    name = gid.replace('-', '_')
    pre = open(os.path.join(HERE, 'adj_pre.txt')).read(); mid = open(os.path.join(HERE, 'adj_mid.txt')).read()
    words = ', '.join(hex(T >> (64 * i) & (2 ** 64 - 1)) for i in range(16))
    body = ',\n'.join('    (%d, %d, %d)' % t for t in ins)
    return f'''import PEqualNP.Defs

namespace PEqualNP.Outside.{name}
{pre}
def instructions : List (ℕ × ℕ × ℕ) := [
{body}]

def witness : Circuit := ⟨instructions.map gateOf, {out}⟩
{mid}
def outputTable : BitVec 1024 := words [{words}]

end PEqualNP.Outside.{name}

open PEqualNP.Outside.{name}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem PEqualNP.Outside.{name} : {st} := by
  exact hcsWitness (n := 10) inputTables outputTable witness {bound} _ basis
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
'''
if __name__ == '__main__':
    gp, gid, outp = sys.argv[1:4]; secs = float(sys.argv[4]) if len(sys.argv) > 4 else 20
    if gp == '-': st = open(sys.argv[5]).read().strip()
    else: st = next(x['statement'] for x in json.load(open(gp))['gaps'] if x['id'] == gid)
    p = parse(st)
    if not p: print('other shape'); sys.exit(4)
    tab, bound = p
    ins, out = build(tab, secs)
    T = table(ins, out)
    exp = sum(1 << r for r in range(1024) if tab >> (32 * (r & 31) + (r >> 5)) & 1)
    assert T == exp, 'table mismatch'
    print(gid, 'bound', bound, 'gates', len(ins))
    if len(ins) > bound: sys.exit(3)
    open(outp, 'w').write(lean(gid, st, bound, ins, out, T))
