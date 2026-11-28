#!/usr/bin/env python3
# gen_r.py <out.lean> [dbg] [swar] [TB RB]: symmetric table + canonical lookup + refuted lists
import sys, pickle
from common import *
out=sys.argv[1]; flags=set(a for a in sys.argv[2:] if not a[0].isdigit())
nums=[float(a) for a in sys.argv[2:] if a[0].isdigit()]
TB=nums[0] if nums else 8000; RB=nums[1] if len(nums)>1 else 4000
DBG='dbg' in flags; D='/home/pnp/pnp-desk/w3420/speed/'
body=open(D+'strip_pre.lean').read()
if 'swar' in flags: body+=open(D+'SPart.lean').read()+open(D+'RPart_S.lean').read()
else: body+=open(D+'RPart.lean').read()
body+='\n'
if DBG: body=open('/home/pnp/pnp-desk/w3420/kbench/pre.txt').read()+body.replace('import Mathlib\nimport PEqualNP.Defs\n','')
R=pickle.load(open(D+'R2.pkl','rb'))
NC.update(pickle.load(open(D+'NC.pkl','rb')))
def scost(l,k):
    prev=layers[k]; L=len(l); c=3.0*L*(L-1)
    for t in children(l,k):
        c+=7
        if k==0 or t in prev: continue
        if k+1-len(t)>=2: c+=10; continue
        c+=20+nodes(t,k)[0]
    return c
def tree(xs):
    if not xs: return '.nil'
    m=len(xs)//2
    return '(.node [%s] %s %s)'%(','.join(map(str,xs[m])),tree(xs[:m]),tree(xs[m+1:]))
nch=0
def fact(name,lhs):
    global body
    if DBG: body+='noncomputable def %s_q : Bool := %s\n#ktime %s_q\n'%(name,lhs,name)
    else: body+='theorem %s_ok : %s = true := by decide +kernel\n'%(name,lhs)
def emit(xs,name,p,cost,B):
    global body,nch
    if len(xs)<=1 or sum(cost[x] for x in xs)<=B:
        nch+=1
        body+='def %s : Tree := %s\n'%(name,tree(xs))
        fact(name,'tall (%s) %s'%(p,name))
    else:
        m=len(xs)//2
        emit(xs[:m],name+'a',p,cost,B); emit(xs[m+1:],name+'b',p,cost,B)
        key='[%s]'%','.join(map(str,xs[m]))
        body+='def %s : Tree := .node %s %sa %sb\n'%(name,key,name,name)
        if DBG: fact(name,'%s %s'%(p,key))
        else: body+='theorem %s_ok : tall (%s) %s = true :=\n  tall_node _ _ _ _ %sa_ok (by decide +kernel) %sb_ok\n'%(name,p,name,name,name)
n=max(layers); prev='BinaryTree.nil'; inv='(inv_leaf false)'
for k in range(1,n+1):
    kp=k-1; rk=R.get(kp,{})
    if rk:
        rn='R%d'%kp; xs=sorted(rk); cost={x:rk[x]+20 for x in xs}
        emit(xs,rn,'refOK cpF %d'%kp,cost,RB)
        rinv='(refuted (cpF_sound false) %s_ok)'%rn
    else:
        rn='BinaryTree.nil'; rinv='(inv_nil false %d)'%kp
    nm='T%d'%k; xs=sorted(layers.get(k,())); cost={x:scost(x,kp) for x in xs}
    emit(xs,nm,'expFast false (RP PR %s %s %d) %s %d'%(prev,rn,kp,prev,kp),cost,TB)
    inv='(level_R PR_sound %s %s %s_ok)'%(inv,rinv,nm)
    prev=nm
fact('start','subsAll base10 (closedS %s %d)'%(prev,n))
if not DBG:
    body+='\ntheorem noStart : NoStart false %d :=\n  start_sym %s start_ok\n\n'%(n,inv)
    body+=open(D+'tail.lean').read()
else: body+='end PEqualNP.Outside.L_meta_3420\n'
open(out,'w').write(body)
print('chunks',nch,'bytes',len(body.encode()),file=sys.stderr)
