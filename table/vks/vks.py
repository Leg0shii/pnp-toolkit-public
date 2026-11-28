"""vks.py T GID out.lean [seedcfg]: value step HasLitSize 4 (table T) 6, k-sandhu compact shape (PR 14959,
same repository, Apache-2.0): enc2 8 5 + NoNot units, variables compacted to the 16 literal rows."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from collections import Counter
from pysat.solvers import Cadical153, Solver
import vgen
S = 5; K = 6; A = 256 + 8 + S + 2
def cvar(v):
    i = v - 1
    return i // A * 16 + i % A % 16 + 1
def clit(x): return cvar(x) if x > 0 else -cvar(-x)

def build(T):
    F = vgen.cnf(T, S)
    F = F + [[-((0 * (S + 1) + j) * A + 3 + 1)] for j in range(S)]
    return [[clit(x) for x in c] for c in F]

def pack_file(T, gates, steps, m, clauses, mod):
    def lit(x): return 2 * x if x > 0 else 2 * (-x) + 1
    adds = {s[0]: s for s in steps}
    need = {steps[-1][0]}; stack = [steps[-1][0]]
    while stack:
        for h in adds[stack.pop()][2]:
            if h > m and h not in need: need.add(h); stack.append(h)
    steps = [s for s in steps if s[0] in need]
    cl = {i: [lit(x) for x in c] for i, c in clauses.items()}
    new = []
    for i, lits, hints in steps:
        Fs = set(lit(x) for x in lits); hout = []; ok = False
        for h in hints:
            U = set(cl[h]) - Fs
            if not U: hout.append(h); ok = True; break
            assert len(U) == 1
            u = next(iter(U)); hout += [h, u]; Fs.add(u ^ 1)
        assert ok
        new.append((i, [lit(x) for x in lits], hout))
    steps = new
    uses = Counter(h for _, _, hs in steps for h in hs[0::2])
    key = {}
    for h in sorted(h for h in uses if h <= m): key[h] = len(key)
    for i, _, _ in steps: key[i] = len(key)
    fk = [key[i + 1] + 1 if i + 1 in key else 0 for i in range(m)]
    toks = [t for (i, lits, hs) in steps for t in ([key[i]] + lits + [0] + [key[x] if j % 2 == 0 else x for j, x in enumerate(hs)])]
    W = max(max(toks), max(fk)).bit_length()
    Kp = 1024 // W
    def pack(ts):
        ws = []
        for k in range(0, len(ts), Kp):
            w = 1
            for t in reversed(ts[k:k + Kp]): w = (w << W) | t
            ws.append(w)
        return ws
    hexl = lambda ws: '\n'.join('  ' + hex(w) + ',' for w in ws).rstrip(',')
    head = open('' + os.path.dirname(os.path.abspath(__file__)) + '/head.tpl').read(); tail = open('' + os.path.dirname(os.path.abspath(__file__)) + '/tail.tpl').read()
    circ = ", ".join(f"⟨.{o}, [{a}, {b}]⟩" for o, (a, b) in gates)
    old = "⟨[⟨.or, [1, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [8, 11]⟩, ⟨.and, [10, 12]⟩], 13⟩"
    assert old in head
    head = head.replace(old, f"⟨[{circ}], 13⟩")
    body = (f"noncomputable def keys : List ℕ :=\n  unpack {W} [\n{hexl(pack(fk))}\n]\n\n"
            f"set_option maxRecDepth 10000 in\ndef words : List ℕ := [\n{hexl(pack(toks))}\n]\n\n")
    tail = tail.replace("checkW compactFormula keys 12 words", f"checkW compactFormula keys {W} words")
    out = head + body + tail
    out = out.replace("V_meta_9718__k6", mod).replace("(965 : ℕ)", f"({T} : ℕ)")
    return out, len(steps), len(toks), W

def main():
    T, gid, outp = int(sys.argv[1]), sys.argv[2], sys.argv[3]
    solver = sys.argv[4] if len(sys.argv) > 4 else 'cd'
    k, gates = vgen.upper(T, 6)
    assert k == 6, ("K", k)
    F = build(T)
    s = Solver(name=solver, bootstrap_with=F, with_proof=True)
    assert not s.solve()
    steps, m, clauses = vgen.drup_to_steps(F, s.get_proof())
    assert steps and not steps[-1][1]
    mod = f"V_{gid.replace('L-','').replace('-','_')}__k6"
    out, n, nt, W = pack_file(T, gates, steps, m, clauses, mod)
    open(outp, 'w').write(out)
    print(gid, T, 'steps', n, 'toks', nt, 'W', W, 'bytes', len(out.encode()))
main()
