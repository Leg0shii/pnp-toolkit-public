#!/usr/bin/env python3
# usage: nodes_rect.py <n> <mode 1|0> <rule: 0 none | 1 rectP1 | r>=2: rectP r>
# Node counts of the fuel DFS of checker/Core.lean (same counting as checker/gen_dfs.py: no history,
# size + cover built in) with the prune rule P = rectP1 / rectP r of rect/RectPart.lean.
# The functions below mirror the Lean definitions one to one (144-bit masks, bit 12*e+i).
import sys, itertools
sys.setrecursionlimit(100000)
n=int(sys.argv[1]); mode=int(sys.argv[2]); RULE=int(sys.argv[3])
base10=[113184, 430348, 902208, 3227782, 5521457, 5689661, 8532035, 11083800, 13501056, 15731968]
base12=[0,16777215]+base10
ONES=16777215; FULL=2**144-1; ROWM=5445847423328601499764522166702896582657
def dom(w,x): return ((w&4095)&(ONES-x))==0 and ((x&(ONES-w))&16773120)==0
def blk(w,x): return dom(w,x) if mode else w==x
def cover(l):
    for e in range(12):
        acc=4095
        for w in l:
            if (w>>e)&1: acc&=(w>>12)
        if acc: return False
    return True
def rectW(x):
    J=(x>>12)^4095; r=0
    for e in range(12):
        if (x>>e)&1: r|=J<<(12*e)
    return r
def orS(x,s): return x|(x>>s)
def orSL(x,s): return x|(x<<s)
def rowsOf(p): return orS(orS(orS(orS(p,6),3),1),1)&ROWM
def colsOf(p): return orS(orS(orS(orS(p,96),48),24),12)&4095
def hullC(p): return orSL(orSL(orSL(orSL(rowsOf(p),6),3),1),1)&orSL(orSL(orSL(orSL(colsOf(p),96),48),24),12)
def hull(p): return hullC(p&FULL)
def tw(l):
    o=t=0
    for a in l: o,t=o|a,t|(o&a)
    return t
def priv(t,a): return hull(a&(t^FULL))
def avOK1(l):
    t=tw(l); acc=0
    for a in l:
        h=priv(t,a)
        if (h&a)!=h or (acc&h)!=0: return False
        acc|=h
    return True
def orL(l):
    r=0
    for a in l: r|=a
    return r
def nextAv(l):
    t=tw(l); nO=orL([priv(t,a) for a in l])^FULL
    return [(a&nO)|priv(t,a) for a in l]
def avOK(r,l):
    for _ in range(r):
        if not avOK1(l): return False
        l=nextAv(l)
        if orL(l)&FULL!=FULL: return False
    return True
tests=[0,0]
def P(l,k):
    if RULE==0 or len(l)!=k+1: return True
    tests[0]+=1
    ok = avOK1([rectW(x) for x in l]) if RULE==1 else avOK(RULE,[rectW(x) for x in l])
    if not ok: tests[1]+=1
    return ok
def children(k,l):
    L=len(l)
    for i in range(L):
        for j in range(i+1,L):
            u=l[i]; v=l[j]
            for w in (u&v,u|v):
                if any(blk(w,x) for x in base12) or any(blk(w,x) for x in l): continue
                for ka,kb in ((0,0),(0,1),(1,0),(1,1)):
                    if L-1+ka+kb > k: continue
                    t=[w]+[x for x in l if (ka or x!=u) and (kb or x!=v)]
                    if not cover(t): continue
                    yield t
memo={}
def nodes(k,l):
    key=(k,tuple(sorted(l)))
    if key in memo: return memo[key]
    r=1
    if P(l,k):
        if all(x==4095 for x in l): raise SystemExit('TARGET REACHED: statement false for n=%d'%n)
        if k>0:
            for t in children(k,l): r+=nodes(k-1,t)
    memo[key]=r
    return r
total=0
for r in range(0,11):
    for s in itertools.combinations(base10,r):
        s=list(s)
        if len(s)>n+1 or not cover(s): continue
        total+=nodes(n,s)
print('n=%d mode=%d rule=%d: DFS nodes (no memo) %d ; distinct states %d ; distinct tight states tested %d, refuted %d'%(n,mode,RULE,total,len(memo),tests[0],tests[1]))
