#!/usr/bin/env python3
# usage: mktable_sym.py <n> <mode 1 dom | 0 neq> <out.txt>
# Symmetry-reduced memo table for the Lean table checker with P = symP classP (sym/SymPart.lean):
# like checker/mktable.py, but a state is stored as the smallest of its 4 images (sorted lists).
# Also replays the checker and prints its work counts (children, plain hits, symmetric hits, rule refutations).
import sys, itertools, json
sys.path.insert(0,'/home/pnp/pnp-desk/w3420/checker')
import classmirror as cm
n=int(sys.argv[1]); mode=int(sys.argv[2]); out=sys.argv[3]
base10=[113184, 430348, 902208, 3227782, 5521457, 5689661, 8532035, 11083800, 13501056, 15731968]
base12=[0,16777215]+base10; ONES=16777215
DS=json.load(open('/home/pnp/pnp-desk/w3420/sym/dsw.json'))
def sig(g,x):
    for m,d in DS[g]:
        t=((x>>d)^x)&m; x=x^t^(t<<d)
    return x
def images(t): return [tuple(sorted(sig(g,x) for x in t)) for g in range(3)]
def canon(t): return min([tuple(t)]+images(t))
def dom(w,x): return ((w&4095)&(ONES-x))==0 and ((x&(ONES-w))&16773120)==0
def blk(w,x): return dom(w,x) if mode else w==x
def cover(l):
    o=0
    for x in l: o|=cm.rectW(x)
    return o==cm.FULL
levels={k:set() for k in range(n+1)}
starts=0
for r in range(11):
    for s in itertools.combinations(base10,r):
        if len(s)>n+1 or not cover(s): continue
        starts+=1
        levels[n].add(canon(s))
rule={}; kids=0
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
                        kids+=1
                        key=(k-1,t)
                        if key not in rule: rule[key]=cm.classP(list(t),k-1)
                        if rule[key]: levels[k-1].add(canon(t))
    print('level',k,len(levels[k]),file=sys.stderr)
with open(out,'w') as f:
    for k in range(n,0,-1):
        for l in sorted(levels[k]): f.write('%d %d %s\n'%(k,len(l),' '.join(map(str,l))))
# replay of the checker: lookup, then P, then symmetric lookup
plain=symhit=ref=0
for (k,t),r in rule.items(): pass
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
                        if not cover(t) or k-1==0: continue
                        if t in levels[k-1]: plain+=1
                        elif not rule[(k-1,t)]: ref+=1
                        elif any(x in levels[k-1] for x in images(t)): symhit+=1
                        else: raise SystemExit('NOT CLOSED')
print('n',n,'mode',mode,'states',sum(len(levels[k]) for k in range(1,n+1)),'per level',[len(levels[k]) for k in range(n,0,-1)],
      'start states',starts,'children',kids,'plain hits',plain,'sym hits',symhit,'refuted by P',ref,'distinct rule calls',len(rule))
