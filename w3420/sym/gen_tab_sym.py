#!/usr/bin/env python3
# usage: gen_tab_sym.py <table.txt> <mode 1|0> <chunk> <P-term> <hP-term|HYP> <out.lean> [dbg]
# Symmetric variant of checker/gen_tab.py: the table lists one state per orbit of the 4 row symmetries
# (sym/mktable_sym.py or cert/table_eq_sym.txt).  Differences to gen_tab.py:
#   * stack: Core (minus end) ++ RectPart ++ ClassPartA ++ ClassPart ++ GoPart ++ GoPartB ++ sym/SymPart ++ tables ++ OrigPart;
#   * level k is checked with the rule `symP (P) T_{k-1} (k-1)` and closed by `level_sym`;
#   * the start states are checked with `closedS` and closed by `start_sym`.
import sys, os
W='/home/pnp/pnp-desk/w3420/'
tab=sys.argv[1]; mode=int(sys.argv[2]); CH=int(sys.argv[3]); P=sys.argv[4]; HP=sys.argv[5]; out=sys.argv[6]
DBG=len(sys.argv)>7 and sys.argv[7]=='dbg'
levels={}
for line in open(tab):
    f=list(map(int,line.split()))
    if not f: continue
    assert len(f)==2+f[1] and f[2:]==sorted(set(f[2:]))
    levels.setdefault(f[0],set()).add(tuple(f[2:]))
n=max(levels)
M='true' if mode else 'false'
end='end PEqualNP.Outside.L_meta_3420'
body=open(W+'checker/Core.lean').read(); body=body[:body.index(end)]
body+=''.join(open(W+f).read()+'\n' for f in ('rect/RectPart.lean','rect/ClassPartA.lean','checker/ClassPart.lean','goproof/GoPart.lean','goproof/GoPartB.lean','sym/SymPart.lean'))
if DBG: body=open(W+'kbench/pre.txt').read()+body.replace('import Mathlib\nimport PEqualNP.Defs\n','')
OPT='set_option maxRecDepth 20000 in\nset_option maxHeartbeats 0 in\n'
def tree(xs):
    if not xs: return '.nil'
    m=len(xs)//2
    return '(.node [%s] %s %s)'%(','.join(map(str,xs[m])),tree(xs[:m]),tree(xs[m+1:]))
nchunk=0
def fact(name,lhs):
    global body
    if DBG: body+='noncomputable def %s_q : Bool := %s\n#ktime %s_q\n'%(name,lhs,name)
    else: body+=OPT+'theorem %s_ok : %s = true := by decide +kernel\n'%(name,lhs)
def emit(xs,name,p):
    global body,nchunk
    if len(xs)<=CH:
        nchunk+=1
        body+='def %s : Tree := %s\n'%(name,tree(xs))
        fact(name,'tall (%s) %s'%(p,name))
    else:
        m=len(xs)//2
        emit(xs[:m],name+'a',p); emit(xs[m+1:],name+'b',p)
        key='[%s]'%','.join(map(str,xs[m]))
        body+='def %s : Tree := .node %s %sa %sb\n'%(name,key,name,name)
        if DBG: fact(name,'%s %s'%(p,key))
        else: body+=OPT+'theorem %s_ok : tall (%s) %s = true :=\n  tall_node _ _ _ _ %sa_ok (by decide +kernel) %sb_ok\n'%(name,p,name,name,name)
hp='hP' if HP=='HYP' else HP
prev='BinaryTree.nil'; inv='(inv_leaf %s)'%M
for k in range(1,n+1):
    nm='T%d'%k
    emit(sorted(levels.get(k,())),nm,'expFast %s (symP (%s) %s %d) %s %d'%(M,P,prev,k-1,prev,k-1))
    inv='(level_sym %s %s %s_ok)'%(hp,inv,nm)
    prev=nm
fact('start','subsAll base10 (closedS %s %d)'%(prev,n))
print('levels',n,'states',sum(map(len,levels.values())),'chunks',nchunk,file=sys.stderr)
if not DBG:
    hyp='(hP : PruneOK %s (%s)) '%(M,P) if HP=='HYP' else ''
    body+='\ntheorem noStart %s: NoStart %s %d :=\n  start_sym %s start_ok\n\n'%(hyp,M,n,inv)
body+=open(W+'checker/OrigPart.lean').read()+'\n' if not DBG else ''
ORIG=open(W+'checker/ORIG_STATEMENT.txt').read().strip()
if not DBG and mode==0 and HP=='HYP' and n==14:
    body+='theorem main_hyp (hP : PruneOK false (%s)) :\n    %s :=\n  orig_sound (noStart hP).toH\n\n'%(P,ORIG)
body+=end+'\n'
if not DBG and mode==0 and HP!='HYP' and n==14:
    body+='\ntheorem PEqualNP.Outside.L_meta_3420 :\n    %s :=\n  PEqualNP.Outside.L_meta_3420.orig_sound PEqualNP.Outside.L_meta_3420.noStart.toH\n'%ORIG
open(out,'w').write(body)
