# shared helpers: symmetric table, class rule mirror, canonical images, child enumeration (m = false: equality blocking)
import sys, json, collections
sys.path.insert(0,'/home/pnp/pnp-desk/w3420/checker')
import classmirror as cm
TAB='/home/pnp/pnp-desk/w3420/cert/table_eq_sym.txt'
layers=collections.defaultdict(set)
for line in open(TAB):
    f=list(map(int,line.split()))
    if f: layers[f[0]].add(tuple(f[2:]))
base12=[0,16777215,113184,430348,902208,3227782,5521457,5689661,8532035,11083800,13501056,15731968]
DS=json.load(open('/home/pnp/pnp-desk/w3420/sym/dsw.json'))
def sig(g,x):
    for m,d in DS[g]:
        t=((x>>d)^x)&m; x=x^t^(t<<d)
    return x
def canon(t): return min([tuple(t)]+[tuple(sorted(sig(g,x) for x in t)) for g in range(3)])
RW={}
def rw(x):
    if x not in RW: RW[x]=cm.rectW(x)
    return RW[x]
NC={}
def nodes(t,k):
    key=(t,k)
    if key not in NC:
        n0=cm.nodes; r=cm.classP(list(t),k); NC[key]=(cm.nodes-n0,r)
    return NC[key]
def children(l,k):
    """children of state l (l has k+1 steps; children k) that pass size and cover tests"""
    L=len(l); out=[]
    for i in range(L):
        for j in range(i+1,L):
            u=l[i];v=l[j]
            for w in (u&v,u|v):
                if w in base12 or w in l: continue
                for ka,kb in ((0,0),(0,1),(1,0),(1,1)):
                    if L-1+ka+kb > k+1: continue
                    t=tuple(sorted([w]+[x for x in l if (ka or x!=u) and (kb or x!=v)]))
                    c=0
                    for x in t: c|=rw(x)
                    if c!=cm.FULL: continue
                    out.append(t)
    return out
