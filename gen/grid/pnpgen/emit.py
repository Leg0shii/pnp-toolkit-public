# Lean text generation.
import os, re, sys
from . import shapes

GRID = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))     # gen/grid
HERE = os.path.dirname(GRID)                                            # gen
sys.path.insert(0, GRID)
import inst_ab


def rd(name):
    return open(os.path.join(HERE, 'lean', name), encoding='utf-8').read()


def rd_ab(name, I):
    """grid template pre / rpart / bridge, instantiated for the instance's grid (I.A one-rows x I.B zero-rows)"""
    return inst_ab.instantiate(name, I.A, I.B)


def sub(text, **kw):
    for k, v in kw.items():
        text = text.replace('@@' + k + '@@', str(v))
    left = re.findall(r'@@\w+@@', text)
    assert not left, left
    return text


def nat_list(xs):
    return '[' + ', '.join(map(str, xs)) + ']'


def sig_text(I):
    """definitions and proofs of the non-trivial symmetries sig1.. (delta-swap networks)"""
    defs = []
    proofs = []
    names = []
    for g, layers in enumerate(I.dsw, 1):
        nm = 'sig%d' % g
        names.append(nm)
        body = ''
        for m, d in layers[:-1]:
            body += 'letN (dsw %d %d x) fun x => ' % (m, d)
        body += 'dsw %d %d x' % layers[-1]
        defs.append('def %s (x : ℕ) : ℕ :=\n  %s\n' % (nm, body))
        nest = 'x'
        for m, d in layers:
            nest = 'dsw %d %d (%s)' % (m, d, nest) if nest != 'x' else 'dsw %d %d x' % (m, d)
        comp = None
        for m, d in layers:
            p = 'dsw_perm %d %d (by decide) (by decide)' % (m, d)
            comp = p if comp is None else '(%s).comp (%s)' % (p, comp)
        proofs.append('theorem %s_perm : BitPerm %s := by\n'
                      '  have e : %s = fun x => %s := by\n'
                      '    funext x; simp only [%s, letN_eq]\n'
                      '  rw [e]\n'
                      '  exact %s\n' % (nm, nm, nm, nest, nm, comp))
    for nm in names:
        proofs.append('theorem %s_base : BaseOK %s := by unfold BaseOK; decide +kernel\n' % (nm, nm))
    # symHas
    terms = ['symHas1 %s prev l' % nm for nm in names]
    expr = terms[-1]
    for t in reversed(terms[:-1]):
        expr = 'bor (%s) (%s)' % (t, expr)
    sh = 'noncomputable def symHas (prev : Tree) (l : List ℕ) : Bool :=\n  %s\n\n' % expr
    sh += ('theorem symHas_sound {m : Bool} {prev : Tree} {k : ℕ} {l : List ℕ}\n'
           '    (hinv : Inv m prev k) (h : symHas prev l = true) : ¬ Reach m l.toFinset k := by\n'
           '  unfold symHas at h\n')
    if len(names) == 1:
        sh += '  exact symHas1_sound sig1_perm sig1_base hinv h\n'
    else:
        sh += '  simp only [bor_eq, Bool.or_eq_true] at h\n'
        sh += '  rcases h with %s\n' % ' | '.join(['h'] * len(names))
        for nm in names:
            sh += '  · exact symHas1_sound %s_perm %s_base hinv h\n' % (nm, nm)
    # canon
    c = 'l'
    cs = [c]
    for nm in names:
        c = 'minL (%s) (img %s l)' % (c, nm) if c != 'l' else 'minL l (img %s l)' % nm
        cs.append(c)
    cd = 'noncomputable def canon (l : List ℕ) : List ℕ := %s\n' % cs[-1]
    cr = ('theorem canon_reach {m : Bool} {l : List ℕ} {k : ℕ} (hnd : l.Nodup) (hR : Reach m l.toFinset k) :\n'
          '    (canon l).Nodup ∧ Reach m (canon l).toFinset k := by\n')
    for g, nm in enumerate(names, 1):
        cr += '  have h%d := img_reach %s_perm %s_base hnd hR\n' % (g, nm, nm)
    cr += '  have c0 : l.Nodup ∧ Reach m l.toFinset k := ⟨hnd, hR⟩\n'
    for g, nm in enumerate(names, 1):
        prev = cs[g - 1]
        pa = prev if prev == 'l' else '(%s)' % prev
        cr += ('  have c%d : (%s).Nodup ∧ Reach m (%s).toFinset k := by\n'
               '    rcases minL_cases %s (img %s l) with e | e <;> rw [e]\n'
               '    · exact c%d\n'
               '    · exact h%d\n' % (g, cs[g], cs[g], pa, nm, g - 1, g))
    cr += '  exact c%d\n' % len(names)
    return dict(SIGDEFS='\n'.join(defs), SIGPROOFS='\n'.join(proofs), SYMHAS=sh, CANONDEF=cd, CANONREACH=cr)


def tree(xs):
    if not xs:
        return '.nil'
    m = len(xs) // 2
    return '(.node [%s] %s %s)' % (','.join(map(str, xs[m])), tree(xs[:m]), tree(xs[m + 1:]))


class Chunks:
    def __init__(self):
        self.body = ''
        self.nch = 0

    def fact(self, name, lhs):
        self.body += 'theorem %s_ok : %s = true := by decide +kernel\n' % (name, lhs)

    def emit(self, xs, name, p, cost, B):
        if len(xs) <= 1 or sum(cost[x] for x in xs) <= B:
            self.nch += 1
            self.body += 'def %s : Tree := %s\n' % (name, tree(xs))
            self.fact(name, 'tall (%s) %s' % (p, name))
        else:
            m = len(xs) // 2
            self.emit(xs[:m], name + 'a', p, cost, B)
            self.emit(xs[m + 1:], name + 'b', p, cost, B)
            key = '[%s]' % ','.join(map(str, xs[m]))
            self.body += 'def %s : Tree := .node %s %sa %sb\n' % (name, key, name, name)
            self.body += ('theorem %s_ok : tall (%s) %s = true :=\n  tall_node _ _ _ _ %sa_ok (by decide +kernel) %sb_ok\n'
                          % (name, p, name, name, name))


def certificate(S, TB, RB):
    """table chunks T1..Tn, refuted lists R<k>, start fact, theorem noStart"""
    C = Chunks()
    n = S.n
    layers = S.layers
    R = S.R
    prev = 'BinaryTree.nil'
    inv = '(inv_leaf false)'
    for k in range(1, n + 1):
        kp = k - 1
        rk = R.get(kp, {})
        if rk:
            rn = 'R%d' % kp
            xs = sorted(rk)
            cost = {x: rk[x] + 20 for x in xs}
            C.emit(xs, rn, 'refOK cpF %d' % kp, cost, RB)
            rinv = '(refuted (cpF_sound false) %s_ok)' % rn
        else:
            rn = 'BinaryTree.nil'
            rinv = '(inv_nil false %d)' % kp
        nm = 'T%d' % k
        xs = sorted(layers.get(k, ()))
        cost = {x: S.scost(x, kp) for x in xs}
        C.emit(xs, nm, 'expFast false (RP PR %s %s %d) %s %d' % (prev, rn, kp, prev, kp), cost, TB)
        inv = '(level_R PR_sound %s %s %s_ok)' % (inv, rinv, nm)
        prev = nm
    C.fact('start', 'subsAll base10 (closedS %s %d)' % (prev, n))
    C.body += '\ntheorem noStart : NoStart false %d :=\n  start_sym %s start_ok\n\n' % (n, inv)
    C.body += 'theorem noStartH : NoStartH false %d := noStart.toH\n\n' % n
    return C.body, C.nch


def bitvec_list(ws, rows):
    return '[' + ', '.join(str(w) for w in ws) + ']'


def bridge(I, statement):
    """row-layout bridge + free-trace theorem + glue for the statement shape + the final theorem"""
    sh = I.cfg['statement']
    kw = dict(N=I.n, ROWS=I.rows, PS=nat_list(I.ps), TARGETS='(%d : BitVec %d)' % (I.target_s, I.rows),
              BASEW=bitvec_list(I.base_s, I.rows), ONES='(%d : BitVec %d)' % (I.ONES, I.rows))
    out = sub(rd_ab('bridge', I), **kw) + '\n'
    out += shapes.glue(I, sh, statement, kw) + '\n'
    out += 'end %s\n\n' % I.ns
    out += 'theorem %s :\n    %s :=\n  %s.shape_sound %s.noStartH\n' % (I.ns, statement, I.ns, I.ns)
    return out


# The verifier loads the import closure of the proof file a second time into anonymous memory (it cannot map the
# .olean files twice), so `import Mathlib` costs 7.3 GB there against 1.76 GB for this list (tools/closure.py).
# The soundness part needs nothing else; it also elaborates 6 times faster in the small environment.
# tools/minimports.py recomputes the list (greedy removal with test compiles of the certificate-free file).
LEAN_IMPORTS = ['Mathlib.Data.Finset.Card', 'Mathlib.Data.Tree.Basic', 'Mathlib.Tactic.NormNum',
                'Mathlib.Data.Nat.Bitwise']


def imports(I, statement):
    mods = list(I.cfg.get('imports', LEAN_IMPORTS))
    if 'PEqualNP.' in statement and 'PEqualNP.Defs' not in mods:
        mods.append('PEqualNP.Defs')
    return '\n'.join('import ' + m for m in mods)


def full(I, S, statement, TB=8000, RB=4000, nocert=False):
    st = sig_text(I)
    body = sub(rd_ab('pre', I), IMPORTS=imports(I, statement), NS=I.ns, BASE10=nat_list(I.base10), SIGDEFS=st['SIGDEFS'],
               SIGPROOFS=st['SIGPROOFS'], SYMHAS=st['SYMHAS'])
    body += sub(rd_ab('rpart', I), CANONDEF=st['CANONDEF'], CANONREACH=st['CANONREACH'])
    body += '\n'
    if nocert:
        cert, nch = ('theorem noStart : NoStart false %d := sorry\n\n'
                     'theorem noStartH : NoStartH false %d := noStart.toH\n\n' % (I.n, I.n)), 0
    else:
        cert, nch = certificate(S, TB, RB)
    body += cert
    body += bridge(I, statement)
    return body, nch


def dev_bridge(I, statement):
    """small file for developing the bridge and the glue: the certificate is replaced by a stub"""
    body = sub(rd('stub_head.lean'), IMPORTS=imports(I, statement), BASE10=nat_list(I.base10)).replace(
        'PEqualNP.Outside.L_meta_3420', I.ns)
    body += 'theorem noStartH : NoStartH false %d := sorry\n\n' % I.n
    body += bridge(I, statement)
    return body
