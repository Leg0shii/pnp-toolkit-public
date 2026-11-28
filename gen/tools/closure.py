#!/usr/bin/env python3
# closure.py <module>... : transitive import closure of Lean modules in the checker tree (sources under lean/ and
# lean/.lake/packages/*/), with the summed size of their compiled files (.olean + .olean.server + .olean.private).
# The verifier loads the lemma file's closure a second time into anonymous memory, so this number is what a proof
# file adds to the checker's peak.
import os, re, sys, glob
ROOT = '/home/pnp/pnp-desk/checkrun/tree/lean'
PK = glob.glob(ROOT + '/.lake/packages/*')
TC = '/home/pnp/.elan/toolchains/leanprover--lean4---v4.36.0'
def find(mod):
    rel = mod.replace('.', '/')
    for base in [ROOT] + PK + [TC + '/src/lean']:
        p = base + '/' + rel + '.lean'
        if os.path.exists(p):
            return p, base
    return None, None
def osize(mod, base):
    rel = mod.replace('.', '/')
    if base.startswith(TC):
        d = TC + '/lib/lean/'
    else:
        d = base + '/.lake/build/lib/lean/'
    s = 0
    for e in ('.olean', '.olean.server', '.olean.private'):
        try: s += os.path.getsize(d + rel + e)
        except OSError: pass
    return s
IMP = re.compile(r'^(?:public\s+|meta\s+|private\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.\']+)')
def header_imports(txt):
    """import lines of the header only: leading comments, `module`, blank lines are skipped; stops at the first other line"""
    out = []
    i = 0
    n = len(txt)
    while i < n:
        if txt.startswith('/-', i):
            depth = 1; i += 2
            while i < n and depth:
                if txt.startswith('/-', i): depth += 1; i += 2
                elif txt.startswith('-/', i): depth -= 1; i += 2
                else: i += 1
            continue
        j = txt.find('\n', i)
        if j < 0: j = n
        line = txt[i:j].strip()
        i = j + 1
        line = line.split('--')[0].strip()
        if not line or line == 'module' or line == 'prelude':
            continue
        m = IMP.match(line)
        if not m:
            break
        out.append(m.group(1))
    return out
def closure(mods):
    seen = {}
    todo = list(mods)
    while todo:
        m = todo.pop()
        if m in seen: continue
        p, base = find(m)
        if p is None:
            seen[m] = 0; continue
        seen[m] = osize(m, base)
        txt = open(p, encoding='utf-8').read()
        for x in header_imports(txt):
            todo.append(x)
        if not m.startswith('Init') and m != 'Init': todo.append('Init')
    return seen
if __name__ == '__main__':
    c = closure(sys.argv[1:])
    print('%d modules, %.2f GB' % (len(c), sum(c.values()) / 1e9))
