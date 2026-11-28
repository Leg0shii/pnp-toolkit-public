# small python DP (no symmetry) on a sample to look at what states look like
import random, sys, itertools
base=[5521457,8532035,3227782,430348,11083800,113184,902208,13501056,15731968,5689661]
T=4095; ONES=(1<<24)-1
names={b:('x%d'%i if i<9 else 'w9') for i,b in enumerate(base)}
def dom(w,d): return (w&4095)&~d==0 and ((d&~w)&0xFFF000)==0
def cover(L):
    for e in range(12):
        acc=0xFFF
        for w in L:
            if (w>>e)&1: acc&=w>>12
        if acc: return False
    return True
def succ(L,s):
    L=list(L); n=len(L); out=set()
    for i in range(n):
        for j in range(i+1,n):
            a,b=L[i],L[j]
            for op in (0,1):
                w=(a|b) if op else (a&b)
                if any(dom(w,d) for d in [0,ONES]+base+L): continue
                if w not in names: names[w]='(%s%s%s)'%(names[a],'|' if op else '&',names[b])
                for ka in (0,1):
                    for kb in (0,1):
                        L2=[x for k,x in enumerate(L) if not (k==i and not ka) and not (k==j and not kb)]+[w]
                        if len(L2)>s: continue
                        if len(L2)==1:
                            if w==T: print('FOUND')
                            continue
                        if not cover(L2): continue
                        out.add(tuple(sorted(L2)))
    return out
random.seed(1)
cur={tuple(sorted(base))}
for s in range(14,6,-1):
    nxt=set()
    for L in cur: nxt|=succ(L,s)
    print('s',s-1,len(nxt))
    samp=random.sample(sorted(nxt),min(len(nxt),6))
    for L in samp:
        print('   K=%d'%(s-1+1-len(L)),' '.join(sorted(names[w] for w in L)))
    if len(nxt)>3000: nxt=set(random.sample(sorted(nxt),3000))
    cur=nxt
