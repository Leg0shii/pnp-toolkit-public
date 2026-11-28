"""gen6.py L-meta-N out.lean : 'Table 2: six-input monotone f ...: every fan-in-two AND/OR/NOT circuit has an AND/OR one no larger'.
Lower bound (only needed when the circuit has a NOT gate, which then costs one gate): live-wire atlas search of the merged L_meta_10856 (Apache-2.0) with free negation, so it bounds the
binary gates of any AND/OR/NOT circuit; inputs fixed to constants are lifted (+1 each, lift_ok).
Upper bound: AND/OR circuit of the same size found by SAT (circsat2)."""
import sys, os, re, json, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
TK = os.environ.get('TK', os.path.dirname(os.path.dirname(HERE)))
sys.path.insert(0, os.path.join(TK, 'table'))
import gen
from gen import *
GAPS = os.environ.get('GAPS', 'gaps.json')
os.environ.setdefault('BLOCK', '96')  # fewer decide blocks: ~80 KB smaller files
os.environ.setdefault('COMPACT', '1')  # minimal perfect hash, rows in slot order: no code table (16647: 1.40 -> 0.83 MB with BLOCK 96)
N = 6

def table_of(st):
    m = re.search(r'Nat\.testBit \((.*?)\) \(∑ i : Fin 6', st)
    expr = m.group(1)
    return eval(expr.replace('^', '**'), {}), expr

def fwordT(tab, pi):
    """512-bit word: input v of f read from position pi[v]."""
    w = 0
    for r in range(512):
        idx = sum(((r >> pi[v]) & 1) << v for v in range(N))
        if (tab >> idx) & 1: w |= 1 << r
    return w

def fixv(T, z, o):
    w = 0
    for r in range(512):
        s = (r & ~z) | o
        if bit(s, T): w |= 1 << r
    return w

def ess(T, js):
    return [j for j in js if any(bit(r, T) != bit(r ^ (1 << j), T) for r in range(512))]

def options(tab):
    T0 = fwordT(tab, list(range(N)))
    act = ess(T0, range(N))
    for nl in (1, 2, 0):
        for lift in itertools.combinations(act, nl):
            for vals in itertools.product((0, 1), repeat=nl):
                z = sum(1 << j for j, c in zip(lift, vals) if c == 0)
                o = sum(1 << j for j, c in zip(lift, vals) if c == 1)
                G0 = fixv(T0, z, o)
                base = ess(G0, [v for v in act if v not in lift])
                if len(base) < 2 or len(base) > 6: continue
                rest = [v for v in range(N) if v not in base and v not in lift]
                order = base + list(lift) + rest
                pi = [0] * N
                for i, v in enumerate(order): pi[v] = i
                yield nl, lift, vals, order, pi

def plan6(tab, L, pick=False):
    found = []
    for nl, lift, vals, order, pi in options(tab):
        nb = len(order) - nl - len([v for v in order[len(order) - 0:]])  # placeholder
        T = fwordT(tab, pi)
        T0 = fwordT(tab, list(range(N)))
        base = [v for v in order if v not in lift and v in ess(fixv(T0, sum(1 << j for j, c in zip(lift, vals) if c == 0), sum(1 << j for j, c in zip(lift, vals) if c == 1)), range(N))]
        nb = len(base)
        # fixed positions nb..8: lifted ones to their values, the rest to 0
        z = o = 0
        for i in range(nb, 9):
            if i < N and order[i] in lift and vals[lift.index(order[i])] == 1: o |= 1 << i
            else: z |= 1 << i
        G = fixv(T, z, o)
        log('try L', L, 'lift', lift, vals, 'base', base)
        try: res = build_base(G, nb, L - nl, False, perslice=os.environ.get('PERSLICE', '1') == '1')
        except (Fail, IndexError, AssertionError) as e: log('base error', repr(e)[:80]); res = None
        if res:
            d = dict(L=L, order=order, nb=nb, nlift=nl, lift=list(lift), vals=list(vals), z=z, o=o, res=res)
            if not pick: return d
            found.append((rows6(res), len(found), d)); log('plan ok, rows', found[-1][0])
            if len(found) >= int(os.environ.get('BESTN', '8')): break
    return min(found)[2] if found else None

def rows6(res):
    kind, a, sl = res
    return a.total + sum(x.total for x in sl)

def mono(tab, s):
    import circsat2
    rows = [(tuple(bool(i >> v & 1) for v in range(N)), bool(tab >> i & 1)) for i in range(64)]
    w = witness(tab, s)
    if w: return w
    g = circsat2.find(N, rows, s, allow_not=False, budget=int(os.environ.get('MONOBUDGET', '2000000')))
    if g == "TIMEOUT": return "TIMEOUT"
    return g if isinstance(g, list) else None

def witness(tab, s):
    # team/notgate/witness6.json (research): {"L-meta-N" or str(tab): [[kind, [a, b]], ...]} ; kind 'and'/'or'
    p = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'witness6.json')
    if not os.path.exists(p): return None
    try: W = json.load(open(p))
    except Exception: return None
    for k in (os.environ.get('GID', ''), str(tab), hex(tab)):
        w = W.get(k) if isinstance(W, dict) else None
        if isinstance(w, dict): w = w.get('gates') or w.get('circuit')
        if w and len(w) <= s:
            gs = [(str(k2).lower(), list(ab)) for k2, ab in w]
            if check(tab, gs): return gs
    return None

def check(tab, gs):
    for i in range(64):
        v = [bool(i >> j & 1) for j in range(N)]
        for k, (a, b) in gs:
            v.append(v[a] and v[b] if k == 'and' else v[a] or v[b])
        if v[-1] != bool(tab >> i & 1): return False
    return True

def solve6(tab):
    best = None
    L = int(os.environ.get('L0', '3'))
    while L <= 14:
        sol = plan6(tab, L)
        if not sol: break
        best = sol; L += 1
    if not best: raise Fail('no plan')
    g = mono(tab, best['L'] + 1)
    if g == "TIMEOUT": raise Fail(f"TIMEOUT witness search for {best['L'] + 1} gates (binary lower bound {best['L']}); retry with witness6.json or larger MONOBUDGET")
    if not g: raise Fail(f"no AND/OR circuit of {best['L'] + 1} gates (binary lower bound {best['L']})")
    best['mono'] = g
    if os.environ.get('BEST', '1') == '1':
        b2 = plan6(tab, best['L'], pick=True)
        if b2 and rows6(b2['res']) < rows6(best['res']): log('BEST rows', rows6(best['res']), '->', rows6(b2['res'])); b2['mono'] = g; best = b2
    return best

TAIL6 = '''def posted (x : Fin 6 → Bool) : Bool := Nat.testBit ({expr}) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)
def sample6 (r : Row) (i : Fin 6) := bit r (fullRoots.getD i.val zero)
theorem table6 : ∀ r, posted (sample6 r) = bit r fullWord := by decide +kernel
theorem raw6 : List.ofFn (fun i : Fin 6 => fullRoots.getD i.val zero) = fullRoots := by decide +kernel
theorem eval6 (gs : List Gate) (o : Nat) (legal : ∀ g ∈ gs, g.op ∈ ({{GateOp.and,GateOp.or,GateOp.not}} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = posted x) : (execute gs fullRoots).getD o zero=fullWord := by
  apply bit_ext
  intro r
  have e : List.ofFn (sample6 r) = fullRoots.map (bit r) := by rw [←raw6,List.map_ofFn]; rfl
  rw [←bRead,exeBits gs r fullRoots (fun g hg => (legal g hg).1),←e]
  exact (h (sample6 r)).trans (table6 r)
theorem binaryLower (low : Lower true fullRoots fullWord {L})
    (gs : List Gate) (o : Nat) (legal : ∀ g ∈ gs, g.op ∈ ({{GateOp.and,GateOp.or,GateOp.not}} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x)=posted x) : {L} ≤ gs.countP (fun g => !isNot g) := by
  have pg : proper fullWord := proper_of _ (by decide +kernel)
  have out := getRep (u:=true) (execute gs fullRoots) o
  rw [eval6 gs o legal h] at out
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
theorem monoShape : ∀ g ∈ mono, g.op ∈ ({{GateOp.and, GateOp.or}} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [mono, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with {rfl} <;> simp
theorem monoEval : ∀ x, Circuit.eval ⟨mono,{out}⟩ (List.ofFn x) = posted x := by decide +kernel
theorem solve (low : Lower true fullRoots fullWord {L}) : {st} := by
  intro s hs
  obtain ⟨⟨gs, o⟩, legal, hsize, correct⟩ := hs
  by_cases clean : ∀ g ∈ gs, g.op ≠ GateOp.not
  · refine ⟨⟨gs, o⟩, ?_, hsize, correct⟩
    intro g hg
    obtain ⟨op, len⟩ := legal g hg
    refine ⟨?_, len⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at op ⊢
    exact op.elim Or.inl (fun h => Or.inr (h.resolve_right (clean g hg)))
  · push Not at clean
    obtain ⟨a, ha, hop⟩ := clean
    have lo := binaryLower low gs o legal (fun x => correct x)
    have less : gs.countP (fun g => !isNot g) < gs.length := by
      by_contra! bad
      have e := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length bad) a ha
      simp [isNot, hop] at e
    refine ⟨⟨mono, {out}⟩, monoShape, ?_, fun x => monoEval x⟩
    change mono.length ≤ s
    have hm : mono.length = {m} := rfl
    change gs.length ≤ s at hsize
    omega
end PEqualNP.Outside.{M}

open PEqualNP.Outside.{M} in
theorem PEqualNP.Outside.{M} : {st} :=
  solve (fullBound {certs})'''

TAILV = '''def posted (x : Fin 6 → Bool) : Bool := ({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def sample6 (r : Row) (i : Fin 6) := bit r (fullRoots.getD i.val zero)
theorem table6 : ∀ r, posted (sample6 r) = bit r fullWord := by decide +kernel
theorem raw6 : List.ofFn (fun i : Fin 6 => fullRoots.getD i.val zero) = fullRoots := by decide +kernel
theorem eval6 (gs : List Gate) (o : Nat) (legal : ∀ g ∈ gs, g.op ∈ ({{GateOp.and,GateOp.or,GateOp.not}} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = posted x) : (execute gs fullRoots).getD o zero=fullWord := by
  apply bit_ext
  intro r
  have e : List.ofFn (sample6 r) = fullRoots.map (bit r) := by rw [←raw6,List.map_ofFn]; rfl
  rw [←bRead,exeBits gs r fullRoots (fun g hg => (legal g hg).1),←e]
  exact (h (sample6 r)).trans (table6 r)
theorem binaryLower (low : Lower true fullRoots fullWord {L})
    (gs : List Gate) (o : Nat) (legal : ∀ g ∈ gs, g.op ∈ ({{GateOp.and,GateOp.or,GateOp.not}} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (h : ∀ x, Circuit.eval ⟨gs,o⟩ (List.ofFn x)=posted x) : {L} ≤ gs.countP (fun g => !isNot g) := by
  have pg : proper fullWord := proper_of _ (by decide +kernel)
  have out := getRep (u:=true) (execute gs fullRoots) o
  rw [eval6 gs o legal h] at out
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

def wit : List Gate := [{circ}]
theorem witShape : ∀ g ∈ wit, g.op ∈ ({{GateOp.and, GateOp.or, GateOp.not}} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with {rfl} <;> simp
theorem witEval : ∀ x, Circuit.eval ⟨wit,{out}⟩ (List.ofFn x) = posted x := by decide +kernel
theorem solve (low : Lower true fullRoots fullWord {L}) : {st} := by
  refine ⟨⟨⟨wit, {out}⟩, witShape, ?_, fun x => witEval x⟩, ?_⟩
  · show wit.length ≤ {K}
    decide
  · intro t ht
    obtain ⟨⟨gs, o⟩, legal, hsize, correct⟩ := ht
    have lo := binaryLower low gs o legal (fun x => correct x)
    have cl : gs.countP (fun g => !isNot g) ≤ gs.length := List.countP_le_length
    change gs.length ≤ t at hsize
    omega
end PEqualNP.Outside.{M}

open PEqualNP.Outside.{M} in
theorem PEqualNP.Outside.{M} : {st} :=
  solve (fullBound {certs})'''

def emit6(gid, st, outp, sol=None, value=None):
    if value: tab, expr = value[0], None
    else: tab, expr = table_of(st)
    if sol is None: sol = solve6(tab)
    L, order, nb, nl = sol['L'], sol['order'], sol['nb'], sol['nlift']
    kind, base, slices = sol['res']
    # CI time grows with rows, not bytes: 16771 compact (15627 rows, 479 KB) took 1208 s on 4 cloud cores (CI: 1200 s, 2 cores).
    # Before COMPACT the 512 KiB size limit capped files near 13000 rows; keep that cap unless SIX_MAXROWS says otherwise
    # (Lead 10:42: no raise for the faster model until w6's 10-file timing sample supports it).
    if os.environ.get('COMPACT') == '1' and rows6(sol['res']) > int(os.environ.get('SIX_MAXROWS', '13000')):
        raise Fail(f"{rows6(sol['res'])} rows: over SIX_MAXROWS, CI time risk")
    pi = [0] * N
    for i, v in enumerate(order): pi[v] = i
    T = fwordT(tab, pi)
    assert fixv(T, sol['z'], sol['o']) == base.T
    M = gid.replace('-', '_') if not value else 'V' + gid.replace('-', '_')[1:] + '__k' + str(value[1])
    if value: st = value[3].replace('@@VALUE@@', str(value[1]))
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
        model = model.replace('def tips (raw : List Sig)', f'def SB : Nat := {SB}\n\ndef tips (raw : List Sig)', 1)
    hdr = ("import Mathlib\nimport PEqualNP.Defs\n\n"
           "-- The signed live-wire search, its checker and the input-fixing lift are copied from the merged\n"
           "-- L_meta_10856 (same repository, Apache-2.0), which follows L_meta_8453 and L_meta_1667.\n"
           "-- New here: the search tables for this six-input function, the lift and the AND/OR circuit.\n\n")
    model = hdr + model[model.index('namespace'):]
    parts = [model]
    atl = []
    if kind == 'tips':
        for j, aj in enumerate(slices): atl.append((f"s{j}", aj, False))
    atl.append(("gb", base, kind == 'tips'))
    for X, a, tips in atl:
        parts.append(f"namespace PEqualNP.Outside.{M}\nopen PEqualNP.Outside.{M}.Model\n" + emit_atlas(X, a) + f"\nend PEqualNP.Outside.{M}")
    parts.append(f"namespace PEqualNP.Outside.{M}\nopen PEqualNP.Outside.{M}.Model PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity")
    for X, a, tips in atl:
        parts.append(emit_blocks(X, a))
    parts.append("def Complete (g : Atlas) := ∀ k ≤ top g, ∀ i < count g k, checkRow g k i = true\n" + gen.FROZEN)
    for X, a, tips in atl:
        bt = bound_thm(X, a, tips)
        if per: bt = bt.replace('getD v.val zero)) SB)', 'getD v.val zero)) (SBf v.val))')
        parts.append(bt)
    fullRoots = "[" + ",".join(f"inputs.getD {pi[v]} zero" for v in range(N)) + "]"
    xs = []
    for j in range(nb, nb + nl):
        for r in range(512):
            if r >> N: continue
            s2 = r ^ (1 << j)
            if bit(r, T) != bit(s2, T): xs.append((j, r, s2)); break
    assert len(xs) == nl
    xsl = "[" + ",".join(f"(inputs.getD {j} zero,{r},{s2})" for j, r, s2 in xs) + "]"
    zf = sol['z'] & ((1 << N) - 1); of = sol['o']
    certs = " ".join(f"(cert{X} : Complete {X}Atlas)" for X, _, _ in atl)
    fb = [f"def fullRoots : List Sig := {fullRoots}", f"def fullWord : Sig := {hex(T)}",
          f"theorem fullBound {certs} : Lower true fullRoots fullWord {L} := by"]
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
    fb.append(f"  have lift := lift_ok (u:=true) (ms:=fixRows {zf} {of}) (raw:=fullRoots) (T:=fullWord) (xs:={xsl}) (by decide +kernel) (proper_of _ (by decide +kernel)) (proper_of _ (by decide +kernel)) low")
    fb.append(f"  have hc : ((({xsl} : List (Sig × Row × Row)).map Prod.fst).toFinset.card) = {nl} := by decide +kernel")
    fb.append("  rw [hc] at lift\n  exact lift")
    parts.append("\n".join(fb))
    g = sol['mono'] if not value else value[2]
    circ = ",".join(f"⟨.{k},[{','.join(map(str, ab))}]⟩" for k, ab in g)
    rf = " | ".join(["rfl"] * len(g))
    if value:
        parts.append(TAILV.format(T=tab, L=L, K=value[1], circ=circ, out=N + len(g) - 1, st=st, M=M, rfl=rf,
                                  certs=" ".join(f"all{X}" for X, _, _ in atl)))
    else: parts.append(TAIL6.format(expr=expr, L=L, m=len(g), circ=circ, out=N + len(g) - 1, st=st, M=M, rfl=rf,
                              certs=" ".join(f"all{X}" for X, _, _ in atl)))
    open(outp, 'w').write("\n".join(parts) + "\n")
    log('wrote', outp, os.path.getsize(outp), 'bytes; base', kind, 'rows', base.total, 'L', L, 'lift', sol['lift'], sol['vals'])

def solveV(tab):
    """value mode: signed bound L (largest plan) and an AND/OR/NOT circuit of exactly L gates => value L."""
    import circsat2
    best = None
    L = int(os.environ.get('L0', '3'))
    while L <= 14:
        sol = plan6(tab, L)
        if not sol: break
        best = sol; L += 1
    if not best: raise Fail('no plan')
    L = best['L']
    rows = [(tuple(bool(i >> v & 1) for v in range(N)), bool(tab >> i & 1)) for i in range(64)]
    g = witness(tab, L) or circsat2.find(N, rows, L, allow_not=True, budget=int(os.environ.get('MONOBUDGET', '2000000')))
    if g == "TIMEOUT": raise Fail(f"TIMEOUT circuit search for {L} gates (signed lower bound {L})")
    if not g: raise Fail(f"no AND/OR/NOT circuit of {L} gates (signed lower bound {L}); needs a monotone bound")
    g = [(str(k), list(ab)) for k, ab in g]
    assert checkN(tab, g)
    if os.environ.get('BEST', '1') == '1':
        b2 = plan6(tab, L, pick=True)
        if b2 and rows6(b2['res']) < rows6(best['res']): best = b2
    return best, g

def checkN(tab, gs):
    for i in range(64):
        v = [bool(i >> j & 1) for j in range(N)]
        for k, ab in gs:
            x = [v[a] for a in ab]
            v.append(all(x) if k == 'and' else any(x) if k == 'or' else not (x[0] if x else False))
        if v[-1] != bool(tab >> i & 1): return False
    return True

def mainV(gid, outdir):
    """gen6.py --value L-meta-N outdir : writes outdir/V_meta_N__kK.lean, prints its path."""
    g = {x['id']: x for x in json.load(open(GAPS))['gaps']}[gid]
    tpl = g['template'].strip()
    T = int(re.search(r'\((\d+) : ℕ\)\.testBit \(PEqualNP\.MetaComplexity\.tableIndex x\)', tpl).group(1))
    sol, circ = solveV(T)
    K = sol['L']
    out = os.path.join(outdir, 'V' + gid.replace('-', '_')[1:] + f'__k{K}.lean')
    emit6(gid, None, out, sol=sol, value=(T, K, circ, tpl))
    print(out)

def main():
    if sys.argv[1] == '--value':
        os.environ['GID'] = sys.argv[2]
        return mainV(sys.argv[2], sys.argv[3])
    gid, outp = sys.argv[1], sys.argv[2]
    os.environ['GID'] = gid
    g = {x['id']: x for x in json.load(open(GAPS))['gaps']}[gid]
    emit6(gid, g['statement'], outp)

if __name__ == '__main__':
    main()
