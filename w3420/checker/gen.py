#!/usr/bin/env python3
# usage: gen.py <n> <mode: 1 dominance | 0 distinct> <out.lean> [template Core.lean]
# Generates the certificate (list of BSTs, level k = 1..n steps left) mirroring the Lean checker,
# and writes a test Lean file = Core.lean + certificate + instantiated theorem.
import sys, itertools
n=int(sys.argv[1]); mode=int(sys.argv[2]); out=sys.argv[3]
core=sys.argv[4] if len(sys.argv)>4 else 'Core.lean'
base10=[113184, 430348, 902208, 3227782, 5521457, 5689661, 8532035, 11083800, 13501056, 15731968]
base12=[0,16777215]+base10
ONES=16777215
def dom(w,d): return ((w&4095)&(ONES-d))==0 and ((d&(ONES-w))&16773120)==0
def blk(w,d): return dom(w,d) if mode else w==d
def cover(l):
    for e in range(12):
        acc=4095
        for w in l:
            if (w>>e)&1: acc&=(w>>12)
        if acc: return False
    return True
def closed_wo_table(l,k):
    # True if closed without table lookup; raises if the target is reached
    if len(l)>k+1: return True
    if not cover(l): return True
    if all(x==4095 for x in l):
        raise SystemExit('TARGET REACHED: statement false for n=%d'%n)
    if k==0: return True
    return False
levels={k:set() for k in range(0,n+1)}
for r in range(0,11):
    for s in itertools.combinations(base10,r):
        if not closed_wo_table(list(s),n): levels[n].add(tuple(s))
for k in range(n,0,-1):
    for l in levels[k]:
        L=len(l)
        for i in range(L):
            for j in range(i+1,L):
                u=l[i]; v=l[j]
                for w in (u&v,u|v):
                    if any(blk(w,d) for d in base12) or any(blk(w,d) for d in l): continue
                    for ka in (0,1):
                        for kb in (0,1):
                            t=[x for x in l if (ka or x!=u) and (kb or x!=v)]
                            t=sorted(t+[w])
                            if not closed_wo_table(t,k-1): levels[k-1].add(tuple(t))
    print('level',k,'states',len(levels[k]),file=sys.stderr)
def tree(xs):
    if not xs: return '.L'
    m=len(xs)//2
    return '(.N %s [%s] %s)'%(tree(xs[:m]),','.join(map(str,xs[m])),tree(xs[m+1:]))
CH=int(sys.argv[5]) if len(sys.argv)>5 else 100   # max states per kernel-checked chunk
DBG=(len(sys.argv)>6 and sys.argv[6]=='dbg')      # emit kernel timing commands instead of theorems
M='true' if mode else 'false'
src=open(core).read()
end='end PEqualNP.Outside.L_meta_3420'
assert end in src
body=src[:src.index(end)]
if DBG:
    body=open('/home/pnp/pnp-desk/w3420/kbench/pre.txt').read()+body.replace('import Mathlib\nimport PEqualNP.Defs\n','')
OPT='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
nchunk=0
def fact(name,lhs):
    global body
    if DBG: body+='noncomputable def %s_q : Bool := %s\n#ktime %s_q\n'%(name,lhs,name)
    else: body+=OPT+'theorem %s_ok : %s = true := by decide +kernel\n'%(name,lhs)
def emit(xs,name,p):
    # defines tree `name` and theorem `name_ok : Tree.all p name = true`
    global body,nchunk
    if len(xs)<=CH:
        nchunk+=1
        body+='def %s : Tree := %s\n'%(name,tree(xs))
        fact(name,'Tree.all (%s) %s'%(p,name))
    else:
        m=len(xs)//2
        emit(xs[:m],name+'a',p); emit(xs[m+1:],name+'b',p)
        key='[%s]'%','.join(map(str,xs[m]))
        body+='def %s : Tree := .N %sa %s %sb\n'%(name,name,key,name)
        if DBG: fact(name,'%s %s'%(p,key))
        else: body+=OPT+'theorem %s_ok : Tree.all (%s) %s = true :=\n  Tree.all_node _ _ _ _ %sa_ok (by decide +kernel) %sb_ok\n'%(name,p,name,name,name)
prev='Tree.L'; inv='(inv_leaf %s)'%M
for k in range(1,n+1):
    nm='T%d'%k
    emit(sorted(levels[k]),nm,'expFast %s %s %d'%(M,prev,k-1))
    inv='(level_fast %s %s_ok)'%(inv,nm)
    prev=nm
fact('start','subsAll base10 (closed %s %d)'%(prev,n))
body+='\ntheorem noStart : NoStart %s %d :=\n  start_sound %s start_ok\n\n'%(M,n,inv)
print('chunks',nchunk,file=sys.stderr)
if DBG: body=body[:body.rindex('\ntheorem noStart')]
body+=end+'\n\n'
if mode==1 and not DBG: body+='''theorem PEqualNP.Outside.L_meta_3420 : ¬ ∃ t : List (BitVec 24), let B : List (BitVec 24) := 0 :: 16777215 :: [5521457, 8532035, 3227782, 430348, 11083800, 113184, 902208, 13501056, 15731968, 5689661];
      t.length ≤ %d ∧ (4095 : BitVec 24) ∈ t ∧ ∀ (j : ℕ) (hj : j < t.length),
        (∀ d ∈ B ++ t.take j, ¬ ((t[j] &&& 4095) &&& ~~~d = 0 ∧ (d &&& ~~~t[j]) &&& 16773120 = 0)) ∧
        ∃ u ∈ B ++ t.take j, ∃ v ∈ B ++ t.take j, t[j] = u &&& v ∨ t[j] = u ||| v :=
  PEqualNP.Outside.L_meta_3420.search_sound %d PEqualNP.Outside.L_meta_3420.noStart
'''%(n,n)
open(out,'w').write(body)
print('total states',sum(len(levels[k]) for k in range(1,n+1)),file=sys.stderr)
