#!/usr/bin/env python3
# usage: strip.py <in.lean> <out.lean> : remove top-level declarations of the namespace that the final theorem
# does not (transitively) mention.  Conservative: a declaration `A.b` counts as mentioned when `A.b` occurs or
# when `b` occurs as a dot component of any identifier (field notation such as `h.mono`).
import sys, re
src=open(sys.argv[1]).read()
ns='namespace PEqualNP.Outside.L_meta_3420\n'; end='end PEqualNP.Outside.L_meta_3420\n'
a=src.index(ns)+len(ns); b=src.rindex(end)
head, body, tail = src[:a], src[a:b], src[b:]
lines=body.split('\n')
KW=re.compile(r"^(theorem|def|noncomputable def|inductive|structure|abbrev)\s+([^\s:({\[]+)")
# block boundaries: a block starts at the first comment/set_option line preceding a keyword line
starts=[]
i=0; n=len(lines)
idx=[k for k,l in enumerate(lines) if KW.match(l)]
blocks=[]
prev_end=0
for t,k in enumerate(idx):
    s=k
    while s-1>=prev_end and (lines[s-1].startswith('set_option') or lines[s-1].startswith('--') or lines[s-1].startswith('/--') or (lines[s-1].strip()!='' and not KW.match(lines[s-1]) and in_doc(lines,s-1,prev_end) if False else False)): s-=1
    # doc comments spanning several lines: walk back while inside an unterminated /-- ... -/
    while True:
        j=s-1
        if j>=prev_end and lines[j].rstrip().endswith('-/') and not lines[j].lstrip().startswith('/--'):
            # find the opening line
            while j>=prev_end and not lines[j].lstrip().startswith('/--'): j-=1
            if j>=prev_end: s=j; continue
        if j>=prev_end and (lines[j].startswith('set_option') or lines[j].startswith('--') or lines[j].startswith('/--')): s=j; continue
        break
    blocks.append([s,k,None]); prev_end=k+1
for t in range(len(blocks)):
    blocks[t][2]=blocks[t+1][0] if t+1<len(blocks) else n
pre='\n'.join(lines[:blocks[0][0]])
decls=[]
for s,k,e in blocks:
    name=KW.match(lines[k]).group(2)
    decls.append((name,'\n'.join(lines[s:e])))
ident=re.compile(r"[A-Za-z_][A-Za-z0-9_'.]*")
def toks(text):
    full=set(); comp=set()
    text=re.sub(r"/--.*?-/","",text,flags=re.S); text=re.sub(r"--[^\n]*","",text)
    for t in ident.findall(text):
        t=t.strip('.'); full.add(t)
        for c in t.split('.'): comp.add(c)
    return full,comp
T=[toks(d[1]) for d in decls]
rootfull,rootcomp=toks(tail)
need=set()
def mentioned(name,full,comp):
    if name in full or name in comp: return True
    if '.' in name:
        last=name.split('.')[-1]
        return last in comp
    return False
changed=True
curfull=set(rootfull); curcomp=set(rootcomp)
while changed:
    changed=False
    for i,(name,text) in enumerate(decls):
        if i in need: continue
        if mentioned(name,curfull,curcomp):
            need.add(i); curfull|=T[i][0]; curcomp|=T[i][1]; changed=True
kept=[decls[i][1] for i in range(len(decls)) if i in need]
dropped=[decls[i][0] for i in range(len(decls)) if i not in need]
out=head+pre+'\n'+'\n'.join(kept)+'\n'+tail
out=re.sub(r"\n{3,}","\n\n",out)
open(sys.argv[2],'w').write(out)
print('declarations',len(decls),'kept',len(need),'dropped',len(dropped),'bytes',len(src.encode()),'->',len(out.encode()),file=sys.stderr)
print(' '.join(dropped),file=sys.stderr)
