#!/usr/bin/env python3
# Python mirror of the Lean function classP (checker/ClassPart.lean); test against cert/vectors_*.txt
import sys
FULL=(1<<144)-1
def rectW(x):
    J=(x>>12)^4095; r=0
    for e in range(12):
        if (x>>e)&1: r|=J<<(12*e)
    return r
def hull(p):
    p&=FULL; rows=0; cols=0
    for e in range(12):
        b=(p>>(12*e))&4095
        if b: rows|=1<<e; cols|=b
    r=0
    for e in range(12):
        if (rows>>e)&1: r|=cols<<(12*e)
    return r
def tw(l):
    o=t=0
    for a in l: t|=o&a; o|=a
    return t
def fld(x,i): return (x>>(144*i))&FULL
def put(x,i,v): return x|(v<<(144*i))
def chk(bc,hs,cs,K):
    pre=0
    for i in range(1,K+1):
        pre|=fld(cs,i)
        h=fld(hs,i)
        if h & (bc|pre) != h: return False
    return True
nodes=0
def go(K,base,items,us,hs,cs):
    global nodes
    if not items: return True
    (a,h),rest=items[0],items[1:]
    bc=base
    for (a2,h2) in rest: bc|=a2
    for j in range(0,K+1):
        if fld(us,j)&h: continue
        nodes+=1
        us2=put(us,j,h); hs2=put(hs,j,hull(fld(us,j)|h)); cs2=put(cs,j,a)
        if chk(bc,hs2,cs2,K) and go(K,base,rest,us2,hs2,cs2): return True
    return False
def sortD(items):
    deg=lambda x: sum(1 for y in items if y[1]&x[1])
    out=[]
    for x in reversed(items):
        i=0
        while i<len(out) and not (deg(out[i])<deg(x)): i+=1
        out.insert(i,x)
    return out
def classP(l,k):
    K=k+1-len(l)
    if K<0: K=0
    As=[rectW(x) for x in l]; t=tw(As)
    hs=[hull(a & (t^FULL)) for a in As]; t2=tw(hs)
    base=0; items=[]
    for a,h in zip(As,hs):
        if h&t2==0: base|=a
        else: items.append((a&FULL,h))
    if K>1: items=sortD(items)
    return go(K,base,items,0,0,0)
if __name__=='__main__':
    bad=0; n=0
    for line in open(sys.argv[1]):
        f=line.split(); K=int(f[0]); m=int(f[1]); ws=list(map(int,f[2:2+m])); exp=int(f[3+m])
        n+=1
        if classP(ws,K+m-1)!=bool(exp): bad+=1
        if len(sys.argv)>2 and n>=int(sys.argv[2]): break
    print('vectors',n,'mismatches',bad,'branch nodes',nodes)
