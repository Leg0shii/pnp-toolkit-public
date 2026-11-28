#!/usr/bin/env python3
"""gen_restrict.py L-meta-N out.lean            (statement from GAPS, default gaps.json)
   gen_restrict.py --stmt 'STATEMENT' NAME out.lean

Shared-gate family, lower-bound side:
  ¬ ∃ C o, FanInTwo C ∧ C.size ≤ S ∧ ∀ x : Fin N → Bool, out_0 = (x a && x b || ...) ∧ out_1 = ... 
where every output is an OR of t products a_j AND b_ij, the a_j are the same for all outputs and every
b_ij occurs once. Proves S < k(2t-1) by the restriction argument (team/c15/LOWERBOUND-research.md).
No search data: the file is the fixed core (restrict_core.lean, next to this script) plus ~15 lines.
Exit code 2 with a reason on stderr if the statement is not of this shape or S >= k(2t-1)."""
import sys, os, re, json
HERE = os.path.dirname(os.path.abspath(__file__))

def fail(msg):
    print('gen_restrict: ' + msg, file=sys.stderr); sys.exit(2)

def parse(st):
    m = re.match(r'^¬ ∃ \(C : PEqualNP\.CircuitLowerBounds\.Circuit\) \(o : Fin (\d+) → ℕ\), '
                 r'PEqualNP\.MetaComplexity\.FanInTwo C ∧ C\.size ≤ (\d+) ∧ ∀ x : Fin (\d+) → Bool, (.*)$', st.strip(), re.S)
    if not m: fail('statement shape not recognised')
    k, S, N, body = int(m[1]), int(m[2]), int(m[3]), m[4]
    outs = re.findall(r'\(C\.wires \(List\.ofFn x\)\)\.getD \(o (\d+)\) false = \(([^()]*)\)', body)
    if len(outs) != k or [int(a) for a, _ in outs] != list(range(k)): fail('outputs not o 0..o k-1 in order')
    rebuilt = ' ∧ '.join(f'(C.wires (List.ofFn x)).getD (o {i}) false = ({e})' for i, (_, e) in enumerate(outs))
    if rebuilt != body.strip(): fail('conjunction shape not recognised')
    terms = []
    for _, e in outs:
        ts = []
        for p in e.split(' || '):
            mm = re.fullmatch(r'x (\d+) && x (\d+)', p.strip())
            if not mm: fail('term not a product of two inputs: ' + p)
            ts.append((int(mm[1]), int(mm[2])))
        terms.append(ts)
    return k, S, N, terms

def shape(k, N, terms):
    t = len(terms[0])
    if any(len(ts) != t for ts in terms): fail('outputs have different numbers of terms')
    count = {}
    for ts in terms:
        for p, q in ts:
            count[p] = count.get(p, 0) + 1; count[q] = count.get(q, 0) + 1
    # shared factor of a product: the one used more often; ties -> first factor
    def split(p, q): return (p, q) if count[p] >= count[q] else (q, p)
    A = [split(p, q)[0] for p, q in terms[0]]
    if len(set(A)) != t: fail('shared factors of output 0 repeat')
    B = []
    for ts in terms:
        row = {}
        for p, q in ts:
            if p in A and q not in A: a, b = p, q
            elif q in A and p not in A: a, b = q, p
            else: fail('a product does not have exactly one shared factor')
            if a in row: fail('shared factor used twice in one output')
            row[a] = b
        B.append([row[a] for a in A])
    flat = [b for r in B for b in r]
    if len(set(flat)) != len(flat) or set(flat) & set(A): fail('private factors are not distinct')
    if max(flat + A) >= N: fail('input index out of range')
    return t, A, B

def emit(name, st, out):
    k, S, N, terms = parse(st)
    t, A, B = shape(k, N, terms)
    bound = k * (2 * t - 1)
    if S >= bound: fail(f'S = {S} is not below the bound k(2t-1) = {bound}')
    core = open(os.path.join(HERE, 'restrict_core.lean')).read().replace('L_meta_15074', name)
    Al = '![' + ', '.join(map(str, A)) + ']'
    Bl = '![' + ', '.join('![' + ', '.join(map(str, r)) + ']' for r in B) + ']'
    def proj(i):
        if k == 1: return 'this'
        return 'this' + '.2' * i + ('.1' if i < k - 1 else '')
    cases = '\n'.join(f'''      · refine ({proj(i)}).trans ?_
        rw [Bool.eq_iff_iff]
        simp [F, term, Fin.exists_fin_succ, or_assoc, and_comm]''' for i in range(k))
    tail = f'''
open PEqualNP.Outside.{name} in
theorem PEqualNP.Outside.{name} : {st.strip()} := by
  rintro ⟨C, o, hC, hs, hx⟩
  have h := lower (N := {N}) (k := {k}) (t := {t}) {Al} {Bl}
    (by decide) (by decide) (by decide) (by decide) C o hC (fun x i => by
      have := hx x
      fin_cases i
{cases})
  omega
'''
    open(out, 'w').write(core + tail)
    print(f'wrote {out} {os.path.getsize(out)} bytes; k={k} t={t} N={N} S={S} bound={bound}', file=sys.stderr)

if __name__ == '__main__':
    if sys.argv[1] == '--stmt':
        emit(sys.argv[3], sys.argv[2], sys.argv[4])
    else:
        gid, out = sys.argv[1], sys.argv[2]
        d = json.load(open(os.environ.get('GAPS', 'gaps.json')))
        g = {x.get('id'): x for x in (d['gaps'] if isinstance(d, dict) else d)}[gid]
        emit(gid.replace('-', '_'), g['statement'], out)
