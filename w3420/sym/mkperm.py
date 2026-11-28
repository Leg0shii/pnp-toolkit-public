#!/usr/bin/env python3
# Delta-swap decomposition of the 3 non-trivial row permutations of search/aut.json (all are involutions).
# Prints, per permutation, the list of (mask, d): bit j <-> bit j+d for every j in mask; checks it on all base words
# and on random words against the direct definition.
import json, random
rp=json.load(open('../search/aut.json'))['rowperms']
base=[113184, 430348, 902208, 3227782, 5521457, 5689661, 8532035, 11083800, 13501056, 15731968]
def ap(p,w): return sum(1<<p[r] for r in range(24) if (w>>r)&1)
def dsw(m,d,x):
    t=((x>>d)^x)&m
    return x^t^(t<<d)
out=[]
for g in range(1,4):
    p=rp[g]
    assert all(p[p[r]]==r for r in range(24)) and all((r<12)==(p[r]<12) for r in range(24))
    ds={}
    for r in range(24):
        if p[r]>r: ds[p[r]-r]=ds.get(p[r]-r,0)|(1<<r)
    L=sorted(ds.items())
    for d,m in L: assert m&(m<<d)==0
    def sig(x):
        for d,m in L: x=dsw(m,d,x)
        return x
    for x in base+[4095,0,16777215]+[random.getrandbits(24) for _ in range(100000)]: assert sig(x)==ap(p,x)
    assert sorted(map(sig,base))==base
    print(g,[(m,d) for d,m in L],'fixed base words:',[x for x in base if sig(x)==x])
    out.append([(m,d) for d,m in L])
json.dump(out,open('dsw.json','w'))
