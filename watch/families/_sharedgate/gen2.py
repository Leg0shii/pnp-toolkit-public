"""gen2.py STMT_FILE GID out.lean : shared-gate family (sums of products sharing inputs), lower bound
  ¬ ∃ C o, FanInTwo C ∧ C.size ≤ S ∧ ∀ x : Fin N → Bool, (C.wires (List.ofFn x)).getD (o j) false = (F_j x) ∧ ...
by the degree count of the accepted L_meta_11868 (k-sandhu, Apache-2.0): every input is live, every input that changes
two outputs gets its own branching wire (first-branch labels, pairwise separated), so gates >= N + F - K.
Also the upper twin  ∃ C o, FanInTwo C ∧ C.size ≤ S ∧ ...  by an explicit circuit (AND terms + OR chains), evaluated by simp.
Prints 'ok lower|upper ...' or 'NONE reason'."""
import sys, re, os, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
BASE = open(os.path.join(HERE, 'base_L_meta_11868.lean')).read().split('\n')
st = open(sys.argv[1]).read().strip(); gid = sys.argv[2]; outp = sys.argv[3]
ns = gid.replace('-', '_')
def die(m): print('NONE', m); sys.exit(2)
mN = re.search(r'∀ x : Fin (\d+) → Bool', st); mK = re.search(r'\(o : Fin (\d+) → ℕ\)', st); mS = re.search(r'C\.size ≤ (\d+)', st)
if not (mN and mK and mS) or 'FanInTwo C' not in st: die('shape')
N, K, S = int(mN[1]), int(mK[1]), int(mS[1])
lower = st.lstrip().startswith('¬')
body = st.split(', ', 1)[1] if False else st
outs = {}
for o, expr in re.findall(r'\.getD \(o (\d+)\) false = \(([^()]*)\)', st):
    terms = [t.strip() for t in expr.split('||')]
    tt = []
    for t in terms:
        m = re.fullmatch(r'x (\d+) && x (\d+)', t) or re.fullmatch(r'x (\d+)', t)
        if not m: die('term ' + t)
        tt.append(tuple(int(v) for v in m.groups()))
    outs[int(o)] = (expr, tt)
if sorted(outs) != list(range(K)): die('outputs')
def ev(x, j): return any(all(x[v] for v in t) for t in outs[j][1])
R = 1 << N
def bits(r): return [bool(r >> i & 1) for i in range(N)]
def upd(x, i, v): y = list(x); y[i] = v; return y
def changes(r, i, j): x = bits(r); return ev(upd(x, i, False), j) != ev(upd(x, i, True), j)
aff = {i: [j for j in range(K) if any(changes(r, i, j) for r in range(R))] for i in range(N)}
EXPRS = [outs[j][0] for j in range(K)]
conj = lambda xs: xs[0] if len(xs) == 1 else '(' + xs[0] + ') ∧ ' + conj(xs[1:]) if False else ' ∧ '.join(xs)
hdr = f"import PEqualNP.Defs\n\n"
if not lower:
    # explicit circuit: per output, AND gates for 2-literal terms, then an OR chain
    gates = []; o_idx = []
    for j in range(K):
        wires = []
        for t in outs[j][1]:
            if len(t) == 1: wires.append(t[0])
            else: gates.append(('and', list(t))); wires.append(N + len(gates) - 1)
        w = wires[0]
        for w2 in wires[1:]:
            gates.append(('or', [w, w2])); w = N + len(gates) - 1
        o_idx.append(w)
    if len(gates) > S: die(f'upper needs {len(gates)} > {S}')
    gl = ",\n    ".join(f"⟨GateOp.{op}, [{', '.join(map(str, ins))}]⟩" for op, ins in gates)
    parts = " ∧ ".join(f"(C.wires (List.ofFn x)).getD (o {j}) false = ({EXPRS[j]})" for j in range(K))
    s = hdr + f"""-- Explicit circuit: one AND gate per product term, then an OR chain per output.

namespace PEqualNP.Outside.{ns}

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circ : Circuit := ⟨[
    {gl}], 0⟩

def outs : Fin {K} → ℕ := ![{', '.join(map(str, o_idx))}]

theorem legal : FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with {' | '.join(['rfl'] * len(gates))} <;> simp

theorem works : ∀ x : Fin {N} → Bool, {parts.replace('C.wires', 'circ.wires').replace('(o ', '(outs ')} := by
  intro x
  simp [circ, outs, Circuit.wires, GateOp.eval, List.ofFn, Fin.foldr, Fin.foldr.loop, Bool.or_assoc]

end PEqualNP.Outside.{ns}

theorem PEqualNP.Outside.{ns} :
    {st} :=
  ⟨PEqualNP.Outside.{ns}.circ, PEqualNP.Outside.{ns}.outs, PEqualNP.Outside.{ns}.legal, by decide, PEqualNP.Outside.{ns}.works⟩
"""
    open(outp, 'w').write(s); print('ok upper', N, K, S, len(gates)); sys.exit(0)
# ---- lower bound
for i in range(N):
    if not aff[i]: die(f'input {i} affects nothing')
sel = [i for i in range(N) if len(aff[i]) >= 2]
F = len(sel)
bound = N + F - K
if S >= bound:   # degree count too weak (3+ outputs): Research's restriction argument, any K x t
    import subprocess
    r = subprocess.run([sys.executable, os.path.join(HERE, 'gen_restrict.py'), '--stmt', st, ns, outp], capture_output=True, text=True)
    if r.returncode == 0: print('ok lower-restrict', (r.stdout.strip().splitlines() or [''])[-1]); sys.exit(0)
    die(f'degree count gives {bound}, need > {S}; gen_restrict: ' + (r.stdout + r.stderr).strip()[-150:])
affOut = [aff[i][0] for i in range(N)]
affRow = [next(r for r in range(R) if changes(r, i, aff[i][0])) for i in range(N)]
fo0 = [aff[i][0] for i in sel]; fo1 = [aff[i][1] for i in sel]
fr0 = [next(r for r in range(R) if changes(r, i, aff[i][0])) for i in sel]
fr1 = [next(r for r in range(R) if changes(r, i, aff[i][1])) for i in sel]
def pin(i, j, r, bb): x = upd(bits(r), i, bool(bb & 1)); return upd(x, j, bool(bb >> 1 & 1))
def okrow(i, j, r): return len({tuple(ev(pin(i, j, r, bb), d) for d in range(K)) for bb in range(4)}) == 4
prow = [[0 if a == b else next((r for r in range(R) if okrow(sel[a], sel[b], r)), None) for b in range(F)] for a in range(F)]
if any(v is None for row in prow for v in row): die('no separating row')
L = BASE
net = '\n'.join(L[:401])
net = re.sub(r'\b8\b', str(N), net).replace('Fin 4', f'Fin {K}').replace('C.gates.length + 4)', f'C.gates.length + {K})')
for a, b in [(f"(label : Fin {N} → Slot C) (inj", f"(label : Fin {F} → Slot C) (inj"),
             ("    12 ≤ C.gates.length := by\n  classical\n  let forks", f"    {bound} ≤ C.gates.length := by\n  classical\n  let forks"),
             (f"have cf : forks.card = {N}", f"have cf : forks.card = {F}"),
             ("have co : (sinks C).card = 4", f"have co : (sinks C).card = {K}"),
             ("-- L-meta-11365 (#15327, Apache-2.0).", "-- L-meta-11365 (#15327, Apache-2.0), via the accepted L_meta_11868 (same repository, Apache-2.0).")]:
    if net.count(a) != 1: die('tpl ' + a)
    net = net.replace(a, b)
net = net.replace('L_meta_11868', ns)
nat = lambda xs: ', '.join(map(str, xs))
pk = ' + '.join(f'(if v {j} then {1 << j} else 0)' for j in range(K))
spec = f"""
def sp (x : Fin {N} → Bool) : Fin {K} → Bool :=
  ![{(','+chr(10)+'    ').join('(' + e + ')' for e in EXPRS)}]

def spRow (row : ℕ) (i : Fin {N}) : Bool := row.testBit i.val

def affectOut : Fin {N} → Fin {K} := ![{nat(affOut)}]
def affectRow : Fin {N} → ℕ := ![{nat(affRow)}]

theorem affectSamples : ∀ i : Fin {N},
    sp (Function.update (spRow (affectRow i)) i false) (affectOut i) ≠
      sp (Function.update (spRow (affectRow i)) i true) (affectOut i) := by
  decide +kernel

def sel : Fin {F} → Fin {N} := ![{nat(sel)}]
def forkOut₀ : Fin {F} → Fin {K} := ![{nat(fo0)}]
def forkOut₁ : Fin {F} → Fin {K} := ![{nat(fo1)}]
def forkRow₀ : Fin {F} → ℕ := ![{nat(fr0)}]
def forkRow₁ : Fin {F} → ℕ := ![{nat(fr1)}]

theorem forkSamples : ∀ i : Fin {F}, forkOut₀ i ≠ forkOut₁ i ∧
    sp (Function.update (spRow (forkRow₀ i)) (sel i) false) (forkOut₀ i) ≠
      sp (Function.update (spRow (forkRow₀ i)) (sel i) true) (forkOut₀ i) ∧
    sp (Function.update (spRow (forkRow₁ i)) (sel i) false) (forkOut₁ i) ≠
      sp (Function.update (spRow (forkRow₁ i)) (sel i) true) (forkOut₁ i) := by
  decide +kernel

def pairInput (i j : Fin {N}) (row : Fin {N} → Bool) (bits : Fin 4) : Fin {N} → Bool :=
  Function.update (Function.update row i (bits.val.testBit 0)) j (bits.val.testBit 1)

theorem pairInput_other (i j k : Fin {N}) (row : Fin {N} → Bool) (bits : Fin 4)
    (hi : k ≠ i) (hj : k ≠ j) :
    pairInput i j row bits k = row k := by
  rw [pairInput, Function.update_of_ne hj, Function.update_of_ne hi]

def packOutput (v : Fin {K} → Bool) : ℕ :=
  {pk}

def pairRows : Fin {F} → Fin {F} → ℕ := ![
  {(','+chr(10)+'  ').join('![' + nat(r) + ']' for r in prow)}]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pairSamples : ∀ i j : Fin {F}, i ≠ j → ∀ a b : Fin 4,
    packOutput (sp (pairInput (sel i) (sel j) (spRow (pairRows i j)) a)) =
      packOutput (sp (pairInput (sel i) (sel j) (spRow (pairRows i j)) b)) → a = b := by
  decide +kernel

theorem pairSeparates : ∀ i j : Fin {F}, i ≠ j →
    Function.Injective (fun bits : Fin 4 => sp (pairInput (sel i) (sel j) (spRow (pairRows i j)) bits)) := by
  intro i j different a b equal
  exact pairSamples i j different a b (congrArg packOutput equal)

"""
route = '\n'.join(L[477:592])
tail = open(os.path.join(HERE, 'route_tail.tpl')).read()
proj = lambda j: '(correct x)' + ''.join(['.2'] * j) + ('.1' if j < K - 1 else '')
cases = '\n'.join(f'    · exact {proj(j)}' for j in range(K))
tail = (tail.replace('@N@', str(N)).replace('@K@', str(K)).replace('@F@', str(F)).replace('@B@', str(bound))
        .replace('@S@', str(S)).replace('@NS@', ns).replace('@STMT@', st).replace('@CASES@', cases))
open(outp, 'w').write(hdr.replace('\n\n', '\n') + net[len('import PEqualNP.Defs\n'):] + '\n' + spec + route + '\n' + tail)
print('ok lower', N, K, S, 'bound', bound, 'forks', F, 'sel', sel)
