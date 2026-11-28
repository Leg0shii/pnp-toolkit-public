import sys, collections
sys.argv=[sys.argv[0]]+sys.argv[1:]
from orders import *
def o_g0(items):   # greedy, ties -> first in list
    rem=[[x,0] for x in items]; out=[]
    while rem:
        b=0
        for i in range(1,len(rem)):
            if rem[b][1]<rem[i][1]: b=i
        x=rem.pop(b)[0]; out.append(x)
        for r in rem:
            if r[0][1]&x[1]: r[1]+=1
    return out
def o_gdeg(items,w=16):   # greedy, ties -> larger degree, then first
    deg=lambda x: sum(1 for y in items if y[1]&x[1])
    rem=[[x,deg(x)] for x in items]; out=[]
    while rem:
        b=0
        for i in range(1,len(rem)):
            if rem[b][1]<rem[i][1]: b=i
        x=rem.pop(b)[0]; out.append(x)
        for r in rem:
            if r[0][1]&x[1]: r[1]+=w
    return out
ORD2={'greedy':o_greedy,'g0':o_g0,'gdeg':o_gdeg,'gdeg1':lambda it:o_gdeg(it,1),'gdeg2':lambda it:o_gdeg(it,2)}
def searchF(K,base,items,tag):
    # my tryF: labels 1..K with prefix tests, then 0
    n=len(items); suf=[0]*(n+1)
    for i in range(n-1,-1,-1): suf[i]=suf[i+1]|items[i][0]
    def go(p,U0,st):
        if p==n: return True
        a,h=items[p]; acc=base|suf[p+1]
        for i in range(K):
            U,H,Q=st[i]; acc|=Q
            if U&h==0:
                cnt[tag,'hull']+=1
                H2=hull(U|h)
                if H2&(acc|a)==H2:
                    cnt[tag,'node']+=1
                    st2=st[:]; st2[i]=(U|h,H2,Q|a)
                    if go(p+1,U0,st2): return True
            cnt[tag,'step']+=1
            if H&acc!=H: return False
        if U0&h==0:
            cnt[tag,'node']+=1
            return go(p+1,U0|h,st)
        return False
    return go(0,0,[(0,0,0)]*K)
f=sys.argv[1]; step=int(sys.argv[2]); calls=collections.Counter(); V=collections.Counter()
for ln,line in enumerate(open(f)):
    if ln%step: continue
    lhs,rhs=line.split('->'); v=list(map(int,lhs.split())); K=v[0]; l=v[2:]
    res=int(rhs.split()[0])
    if K==0 or len(set(l))!=len(l): continue
    base,items=setup(l); calls[K,res]+=1; V[len(items)]+=1
    for name,o in ORD2.items():
        r=searchF(K,base,o(items),(K,res,name))
        assert r==bool(res),(line,name)
print(dict(calls)); print('V',sorted(V.items()))
for (K,res) in sorted(calls):
    for name in ORD2:
        tag=(K,res,name); print(K,res,name,'node',cnt[tag,'node'],'hull',cnt[tag,'hull'],'step',cnt[tag,'step'])
