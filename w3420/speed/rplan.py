# rplan.py [KT]: refuted canonical children with K >= KT, per level k -> R<KT>.pkl
import sys, pickle, collections
from common import *
KT=int(sys.argv[1]) if len(sys.argv)>1 else 2
R=collections.defaultdict(dict); inline=collections.Counter()
for lev in sorted(layers):
    k=lev-1; prev=layers[k]
    for l in layers[lev]:
        for t in children(l,k):
            if k==0 or t in prev: continue
            K=k+1-len(t)
            if K>=KT:
                ct=canon(t)
                if ct in prev: continue
                n,r=nodes(ct,k); assert not r
                R[k][ct]=n
            else: inline[lev]+=nodes(t,k)[0]
for k in sorted(R): print('R',k,len(R[k]),sum(R[k].values()),'inline',inline[k+1])
pickle.dump(dict(R),open('R%d.pkl'%KT,'wb'))
pickle.dump(NC,open('NC.pkl','wb'))
