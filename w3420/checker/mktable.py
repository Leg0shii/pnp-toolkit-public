#!/usr/bin/env python3
# usage: mktable.py <n> <mode 1 dom | 0 neq> <out.txt>
# Memo table for the Lean table checker with P = classP: states (k, sorted l) that pass size, cover and the
# class rule and must be expanded.  Side condition = the checker's: w not blocked by base12 or the live list.
import sys, itertools, classmirror as cm
n=int(sys.argv[1]); mode=int(sys.argv[2]); out=sys.argv[3]
base10=[113184, 430348, 902208, 3227782, 5521457, 5689661, 8532035, 11083800, 13501056, 15731968]
base12=[0,16777215]+base10; ONES=16777215
def dom(w,x): return ((w&4095)&(ONES-x))==0 and ((x&(ONES-w))&16773120)==0
def blk(w,x): return dom(w,x) if mode else w==x
def cover(l):
    o=0
    for x in l: o|=cm.rectW(x)
    return o==cm.FULL
levels={k:set() for k in range(n+1)}
for r in range(11):
    for s in itertools.combinations(base10,r):
        if len(s)>n+1 or not cover(s): continue
        levels[n].add(tuple(s))
rule={}
for k in range(n,0,-1):
    for l in sorted(levels[k]):
        L=len(l)
        for i in range(L):
            for j in range(i+1,L):
                u=l[i]; v=l[j]
                for w in (u&v,u|v):
                    if any(blk(w,x) for x in base12) or any(blk(w,x) for x in l): continue
                    for ka,kb in ((0,0),(0,1),(1,0),(1,1)):
                        if L-1+ka+kb > k: continue
                        t=tuple(sorted([w]+[x for x in l if (ka or x!=u) and (kb or x!=v)]))
                        if not cover(t): continue
                        if all(x==4095 for x in t): raise SystemExit('TARGET REACHED')
                        if k-1==0: continue
                        key=(k-1,t)
                        if key not in rule: rule[key]=cm.classP(list(t),k-1)
                        if rule[key]: levels[k-1].add(t)
    print('level',k,len(levels[k]),file=sys.stderr)
with open(out,'w') as f:
    for k in range(n,0,-1):
        for l in sorted(levels[k]): f.write('%d %d %s\n'%(k,len(l),' '.join(map(str,l))))
print('states',sum(len(levels[k]) for k in range(1,n+1)),'distinct rule calls',len(rule))
