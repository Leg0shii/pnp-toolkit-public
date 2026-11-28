#!/usr/bin/env python3
# minimports.py <config.json> [candidate modules...]
# Finds a minimal Mathlib import list for the generated proof text: the soundness part + bridge + statement glue of
# the config (certificate replaced by a stub; the certificate itself needs no further imports) is compiled with a
# shrinking header; a module is dropped when the file still compiles without it.  Each trial is a small build
# (about 10 s, CAP 3 GB).  Prints the minimal list and the compiled size of its import closure (closure.py), which is
# what the official verifier holds a second time in anonymous memory.
import sys, os, subprocess
G = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, G)
sys.path.insert(0, os.path.join(G, 'tools'))
from pnpgen import emit
import closure


def compiles(body, mods, tag):
    f = os.path.join(G, 'dev', 'mi_%s.lean' % tag)
    o = os.path.join(G, 'dev', 'mi_%s.out' % tag)
    open(f, 'w', encoding='utf-8').write(''.join('import %s\n' % m for m in mods) + body)
    env = dict(os.environ, NOLOCK='1', CAP='3')
    r = subprocess.run([os.path.join(G, 'lrun.sh'), '300', f, o], env=env)
    out = open(o, encoding='utf-8').read()
    return r.returncode == 0 and ': error' not in out


def size(mods):
    c = closure.closure(mods)
    return len(c), sum(c.values()) / 1e9


def main():
    cfg = sys.argv[1]
    cand = sys.argv[2:] or list(emit.LEAN_IMPORTS)
    base = os.path.join(G, 'dev', 'mi_base.lean')
    subprocess.run([sys.executable, os.path.join(G, 'gen.py'), cfg, base, '--no-cert'], check=True,
                   stderr=subprocess.DEVNULL)
    txt = open(base, encoding='utf-8').read().split('\n')
    k = 0
    fixed = []
    while txt[k].startswith('import '):
        m = txt[k][7:]
        if not m.startswith('Mathlib'):
            fixed.append(m)          # project modules the statement needs stay
        k += 1
    body = '\n'.join(txt[k:])
    if not compiles(body, fixed + cand, 'all'):
        raise SystemExit('the candidate list does not compile: see dev/mi_all.out')
    print('start', cand, 'closure %d modules %.2f GB' % size(fixed + cand), flush=True)
    keep = list(cand)
    # try to drop the modules with the largest own closure first
    for m in sorted(cand, key=lambda m: -size([m])[1]):
        trial = [x for x in keep if x != m]
        if compiles(body, fixed + trial, 'try'):
            keep = trial
            print('  dropped', m, '-> closure %d modules %.2f GB' % size(fixed + keep), flush=True)
        else:
            print('  needed ', m, flush=True)
    print('minimal:', fixed + keep, 'closure %d modules %.2f GB' % size(fixed + keep))


if __name__ == '__main__':
    main()
