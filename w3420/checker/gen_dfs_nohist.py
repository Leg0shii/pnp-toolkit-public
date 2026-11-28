#!/usr/bin/env python3
# usage: gen_dfs.py <n> <mode 1|0> <d> <budget> <out.lean> [dbg]
# Fuel-DFS certificate: the kernel runs the search.  The top d levels are run by one theorem; the
# distinct states at depth d (cubes) are stored in a Tree with key k :: l and closed by chunk
# theorems of at most <budget> DFS nodes each.  Mirrors checker/Core.lean (node / dfs' / startD).
import sys, itertools
sys.setrecursionlimit(100000)
n=int(sys.argv[1]); mode=int(sys.argv[2]); d=int(sys.argv[3]); BUD=int(sys.argv[4]); out=sys.argv[5]
DBG=len(sys.argv)>6 and sys.argv[6]=='dbg'
base10=[113184, 430348, 902208, 3227782, 5521457, 5689661, 8532035, 11083800, 13501056, 15731968]
base12=[0,16777215]+base10
ONES=16777215
def dom(w,x): return ((w&4095)&(ONES-x))==0 and ((x&(ONES-w))&16773120)==0
def blk(w,x): return dom(w,x) if mode else w==x
def cover(l):
    for e in range(12):
        acc=4095
        for w in l:
            if (w>>e)&1: acc&=(w>>12)
        if acc: return False
    return True
def children(k,l):
    # k = steps left at l (k >= 1); yields the child lists (k-1 steps left) the checker descends into
    L=len(l)
    for i in range(L):
        for j in range(i+1,L):
            u=l[i]; v=l[j]
            for w in (u&v,u|v):
                if any(blk(w,x) for x in base12) or any(blk(w,x) for x in l): continue
                for ka,kb in ((0,0),(0,1),(1,0),(1,1)):
                    if L-1+ka+kb > k: continue          # size of the child must be <= (k-1)+1
                    t=[w]+[x for x in l if (ka or x!=u) and (kb or x!=v)]
                    if not cover(t): continue
                    yield t
memo={}
def nodes(k,l):
    # number of DFS nodes below (and including) the state, no memo in the kernel
    key=(k,tuple(sorted(l)))
    if key in memo: return memo[key]
    if all(x==4095 for x in l): raise SystemExit('TARGET REACHED: statement false for n=%d'%n)
    r=1
    if k>0:
        for t in children(k,l): r+=nodes(k-1,t)
    memo[key]=r
    return r
cubes={}; topnodes=0
def top(f,k,l):
    global topnodes
    if f==0:
        cubes[(k,)+tuple(l)]=nodes(k,l); return
    topnodes+=1
    if all(x==4095 for x in l): raise SystemExit('TARGET REACHED')
    if k>0:
        for t in children(k,l): top(f-1,k-1,t)
total=0
for r in range(0,11):
    for s in itertools.combinations(base10,r):
        s=list(s)
        if len(s)>n+1 or not cover(s): continue
        total+=nodes(n,s)
        top(d,n,s)
print('n=%d total DFS nodes (no memo) %d ; distinct states %d ; top nodes %d ; cubes %d ; biggest cube %d'%(n,total,len(memo),topnodes,len(cubes),max(cubes.values()) if cubes else 0),file=sys.stderr)
if out=='-': sys.exit(0)
M='true' if mode else 'false'
P='(fun _ _ => true)'; HP='(PruneOK.triv %s)'%M
src=open('Core.lean').read()
end='end PEqualNP.Outside.L_meta_3420'
body=src[:src.index(end)]
if DBG: body=open('/home/pnp/pnp-desk/w3420/kbench/pre.txt').read()+body.replace('import Mathlib\nimport PEqualNP.Defs\n','')
OPT='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
keys=sorted(cubes)
def tree(xs):
    if not xs: return '.L'
    m=len(xs)//2
    return '(.N %s [%s] %s)'%(tree(xs[:m]),','.join(map(str,xs[m])),tree(xs[m+1:]))
nchunk=0
def fact(name,lhs):
    global body
    if DBG: body+='noncomputable def %s_q : Bool := %s\n#ktime %s_q\n'%(name,lhs,name)
    else: body+=OPT+'theorem %s_ok : %s = true := by decide +kernel\n'%(name,lhs)
def emit(xs,name):
    global body,nchunk
    wt=sum(cubes[x] for x in xs)
    if wt<=BUD or len(xs)<=1:
        nchunk+=1
        body+='def %s : Tree := %s\n'%(name,tree(xs))
        fact(name,'Tree.all (cubeRun %s %s) %s'%(M,P,name))
    else:
        m=len(xs)//2
        emit(xs[:m],name+'a'); emit(xs[m+1:],name+'b')
        key='[%s]'%','.join(map(str,xs[m]))
        body+='def %s : Tree := .N %sa %s %sb\n'%(name,name,key,name)
        if DBG: fact(name,'cubeRun %s %s %s'%(M,P,key))
        else: body+=OPT+'theorem %s_ok : Tree.all (cubeRun %s %s) %s = true :=\n  Tree.all_node _ _ _ _ %sa_ok (by decide +kernel) %sb_ok\n'%(name,M,P,name,name,name)
emit(keys,'C')
fact('top','subsAll base10 (startD (dfs\' %s %s (cubeLeaf C) %d) %d)'%(M,P,d,n))
print('chunks',nchunk,file=sys.stderr)
if not DBG:
    body+='\ntheorem noStart : NoStart %s %d :=\n  dfs_top %s C_ok %d %d top_ok\n\n'%(M,n,HP,d,n)
body+=end+'\n\n'
if mode==1 and not DBG: body+='''theorem PEqualNP.Outside.L_meta_3420 : ¬ ∃ t : List (BitVec 24), let B : List (BitVec 24) := 0 :: 16777215 :: [5521457, 8532035, 3227782, 430348, 11083800, 113184, 902208, 13501056, 15731968, 5689661];
      t.length ≤ %d ∧ (4095 : BitVec 24) ∈ t ∧ ∀ (j : ℕ) (hj : j < t.length),
        (∀ d ∈ B ++ t.take j, ¬ ((t[j] &&& 4095) &&& ~~~d = 0 ∧ (d &&& ~~~t[j]) &&& 16773120 = 0)) ∧
        ∃ u ∈ B ++ t.take j, ∃ v ∈ B ++ t.take j, t[j] = u &&& v ∨ t[j] = u ||| v :=
  PEqualNP.Outside.L_meta_3420.search_sound %d PEqualNP.Outside.L_meta_3420.noStart
'''%(n,n)
open(out,'w').write(body)
