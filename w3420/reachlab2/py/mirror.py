# Python mirror of classF (ClassFastPart.lean): check against all test vectors
import sys, collections
sys.argv=[sys.argv[0],'x','1']
exec(open('orders.py').read().split("if __name__")[0])
exec(open('orders2.py').read().split("f=sys.argv[1]")[0].replace("from orders import *",""))
def classF(l,k):
    As=[rectW(x) for x in l]; t=tw(As)
    hs=[hull(a&(t^FULL)) for a in As]
    if len(l)==k+1:
        acc=0
        for a,h in zip(As,hs):
            if h&a!=h or acc&h: return False
            acc|=h
        return True
    K=max(0,k+1-len(l)); T2=tw(hs); base=0; items=[]
    for a,h in zip(As,hs):
        if h&T2==0: base|=a
        else: items.append((a,h))
    return searchF(K,base,o_g0(items),'m')
bad=n=0
for f in ['../../cert/vectors_dom.txt','../../cert/vectors_none.txt']:
    for line in open(f):
        lhs,rhs=line.split('->'); v=list(map(int,lhs.split())); K=v[0]; l=v[2:]
        if len(set(l))!=len(l): continue
        n+=1
        if classF(l,K+len(l)-1)!=bool(int(rhs.split()[0])): bad+=1
print('vectors',n,'mismatches',bad)
