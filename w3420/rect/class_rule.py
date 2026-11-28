#!/usr/bin/env python3
# Mirror of the Lean class rule (rect/ClassPart.lean: classOK / go / tryN / chk), 144-bit masks.
# usage: class_rule.py vectors <file>      compare with cert/vectors_*.txt
#        class_rule.py count <n> <mode> <maxK>   DFS counts in the convention of checker/gen_dfs.py
import sys, itertools
sys.setrecursionlimit(100000)
FULL=2**144-1; ROWM=5445847423328601499764522166702896582657; ONES=16777215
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
def orL(l):
    r=0
    for a in l: r|=a
    return r
stat={'calls':0,'branch':0,'chk':0}
def chk(acc,st):
    for U,Q in st:
        stat['chk']+=1
        acc|=Q; h=hull(U)
        if h&acc!=h: return False
    return True
def go(t,base,vs,U0,st):
    if not vs: return True
    stat['branch']+=1
    a=vs[0]; rest=vs[1:]; h=priv(t,a); b=base|orL(rest)
    if U0&h==0 and chk(b,st) and go(t,base,rest,U0|h,st): return True
    for i in range(len(st)-1,-1,-1):
        U,Q=st[i]
        if U&h==0:
            st2=st[:i]+[(U|h,Q|a)]+st[i+1:]
            if chk(b,st2) and go(t,base,rest,U0,st2): return True
    return False
def classOK(K,as_):
    stat['calls']+=1
    t=tw(as_); T2=tw([priv(t,a) for a in as_])
    free=lambda a: priv(t,a)&T2==0
    base=orL([a for a in as_ if free(a)])
    return go(t,base,[a for a in as_ if not free(a)],0,[(0,0)]*K)
def classP(l,k,maxK=99):
    K=k+1-len(l)
    if K<0 or K>maxK: return True
    return classOK(K,[rectW(x) for x in l])
if sys.argv[1]=='vectors':
    bad=tot=0
    for line in open(sys.argv[2]):
        p=line.split(); K=int(p[0]); n=int(p[1]); ws=list(map(int,p[2:2+n])); exp=int(p[3+n])
        if len(set(ws))!=n: continue
        tot+=1
        if classOK(K,[rectW(x) for x in ws])!=bool(exp): bad+=1
    print('vectors',tot,'mismatches',bad,stat)
else:
    n=int(sys.argv[2]); mode=int(sys.argv[3]); maxK=int(sys.argv[4])
    base10=[113184, 430348, 902208, 3227782, 5521457, 5689661, 8532035, 11083800, 13501056, 15731968]
    base12=[0,ONES]+base10
    def dom(w,x): return ((w&4095)&(ONES-x))==0 and ((x&(ONES-w))&16773120)==0
    def blk(w,x): return dom(w,x) if mode else w==x
    def cover(l): return orL([rectW(x) for x in l])==FULL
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
        r=(1,0)
        if classP(l,k,maxK):
            if all(x==4095 for x in l): raise SystemExit('TARGET REACHED')
            v,e=1,1
            if k>0:
                for t in children(k,l):
                    a,b=nodes(k-1,t); v+=a; e+=b
            r=(v,e)
        memo[key]=r
        return r
    V=E=0
    for r in range(0,11):
        for s in itertools.combinations(base10,r):
            s=list(s)
            if len(s)>n+1 or not cover(s): continue
            a,b=nodes(n,s); V+=a; E+=b
    print('n=%d mode=%d maxK=%d: visited %d expanded %d ; distinct states %d ; %s (rule work on distinct states only)'%(n,mode,maxK,V,E,len(memo),stat))
