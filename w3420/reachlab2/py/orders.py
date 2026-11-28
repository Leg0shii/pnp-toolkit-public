#!/usr/bin/env python3
# node counts of the labelling search for several static vertex orders (refuted vectors only)
import sys, collections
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
def setup(l):
    As=[rectW(x) for x in l]; t=tw(As)
    hs=[hull(a&(t^FULL)) for a in As]; T2=tw(hs)
    base=0; items=[]
    for a,h in zip(As,hs):
        if h&T2==0: base|=a
        else: items.append((a,h))
    return base,items
cnt=collections.Counter()
def search(K,base,items,partial,tag):
    # labels: 0 first, then K..1 ; partial: retest only classes 1..t
    n=len(items)
    suf=[0]*(n+1)
    for i in range(n-1,-1,-1): suf[i]=suf[i+1]|items[i][0]
    def chk(acc,U,Q,upto):
        for i in range(1,upto+1):
            acc|=Q[i]
            if U[i]:
                cnt[tag,'cov']+=1
                h=hull(U[i])
                if h&acc!=h: return False
        return True
    def go(p,U,Q):
        if p==n: return True
        a,h=items[p]; bacc=base|suf[p+1]
        for t in [0]+list(range(K,0,-1)):
            cnt[tag,'try']+=1
            if U[t]&h: continue
            cnt[tag,'node']+=1
            U2=U[:]; Q2=Q[:]; U2[t]|=h; Q2[t]|=a
            if chk(bacc,U2,Q2,(t if (partial and t>0) else K)) and go(p+1,U2,Q2): return True
        return False
    return go(0,[0]*(K+1),[0]*(K+1))
def o_list(items): return items
def o_deg(items):
    deg=lambda x: sum(1 for y in items if y[1]&x[1])
    return sorted(items,key=lambda x:-deg(x))
def o_greedy(items):
    rem=list(items); out=[]
    while rem:
        best=max(range(len(rem)),key=lambda i:(sum(1 for y in out if y[1]&rem[i][1]),bin(rem[i][1]).count('1'),-i))
        out.append(rem.pop(best))
    return out
def o_conn(items):
    # next = first remaining item whose hull meets the union of the placed hulls, else first remaining
    rem=list(items); out=[]; P=0
    while rem:
        j=next((i for i,x in enumerate(rem) if x[1]&P),0)
        x=rem.pop(j); out.append(x); P|=x[1]
    return out
def o_conn_deg(items): return o_conn(o_deg(items))
ORD={'list':o_list,'deg':o_deg,'greedy':o_greedy,'conn':o_conn,'conndeg':o_conn_deg}
if __name__=='__main__':
    f=sys.argv[1]; step=int(sys.argv[2])
    calls=collections.Counter()
    for ln,line in enumerate(open(f)):
        if ln%step: continue
        lhs,rhs=line.split('->'); v=list(map(int,lhs.split())); K=v[0]; l=v[2:]
        res=int(rhs.split()[0])
        if res!=0 or K==0: continue
        if len(set(l))!=len(l): continue
        base,items=setup(l); calls[K]+=1
        for name,o in ORD.items():
            for partial in (0,1):
                tag=(K,name,partial)
                r=search(K,base,o(items),partial,tag)
                assert not r,(line,name)
    print('calls',dict(calls))
    for K in sorted(calls):
        for name in ORD:
            for partial in (0,1):
                tag=(K,name,partial)
                print(K,name,partial,'try',cnt[tag,'try'],'node',cnt[tag,'node'],'cov',cnt[tag,'cov'])
