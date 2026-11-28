#!/usr/bin/env python3
# Replays the Lean table checker (expOK with P = classP) on cert/table_nosym.txt in Python; counts work.
import sys, itertools, classmirror as cm
base10=[113184, 430348, 902208, 3227782, 5521457, 5689661, 8532035, 11083800, 13501056, 15731968]
base12=[0,16777215]+base10; ONES=16777215
def dom(w,x): return ((w&4095)&(ONES-x))==0 and ((x&(ONES-w))&16773120)==0
levels={}
for line in open(sys.argv[1]):
    f=list(map(int,line.split())); levels.setdefault(f[0],set()).add(tuple(f[2:]))
n=max(levels)
calls=0; byK={}; nodesK={}; missing=0; cands=0
def cover(l):
    o=0
    for x in l: o|=cm.rectW(x)
    return o==cm.FULL
for k in sorted(levels):          # state has k steps left; children have k-1
    for l in levels[k]:
        assert list(l)==sorted(set(l)) and l!=(4095,)
        L=len(l)
        for i in range(L):
            for j in range(i+1,L):
                u=l[i]; v=l[j]
                for w in (u&v,u|v):
                    if any(dom(w,x) for x in base12) or any(dom(w,x) for x in l): continue
                    cands+=1
                    for ka,kb in ((0,0),(0,1),(1,0),(1,1)):
                        if L-1+ka+kb > k: continue
                        t=tuple(sorted([w]+[x for x in l if (ka or x!=u) and (kb or x!=v)]))
                        if not cover(t): continue
                        if k-1==0:
                            if all(x==4095 for x in t): print('TARGET'); 
                            continue
                        K=k-len(t); calls+=1; byK[K]=byK.get(K,0)+1
                        n0=cm.nodes
                        ok=cm.classP(list(t),k-1)
                        nodesK[K]=nodesK.get(K,0)+cm.nodes-n0
                        if not ok: continue
                        if t not in levels.get(k-1,()): missing+=1
# start states
st=0
for r in range(11):
    for s in itertools.combinations(base10,r):
        if len(s)>n+1 or not cover(s): continue
        st+=1
        if tuple(s) not in levels[n]: missing+=1
print('n',n,'table states',sum(map(len,levels.values())),'non-blocked candidates',cands,'rule calls',calls,'by K',sorted(byK.items()),'branch nodes by K',sorted(nodesK.items()),'start states',st,'MISSING',missing)
