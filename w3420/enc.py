# SAT encoding of L-meta-3420: does a 24-word list exist with the stated properties?
import sys, itertools
B=24; N=24
base=[5521457,8532035,3227782,430348,11083800,113184,902208,13501056,15731968,5689661]
TGT=4095; ONES=(1<<24)-1
nv=0; cl=[]
def new(): 
    global nv; nv+=1; return nv
W=[[new() for b in range(B)] for i in range(N)]
for i,v in enumerate(base):
    for b in range(B): cl.append([W[i][b] if (v>>b)&1 else -W[i][b]])
for b in range(B): cl.append([W[23][b] if (TGT>>b)&1 else -W[23][b]])
def eqconst(i,v):  # aux var e <-> wire i == v
    e=new(); lits=[W[i][b] if (v>>b)&1 else -W[i][b] for b in range(B)]
    for l in lits: cl.append([-e,l])
    cl.append([e]+[-l for l in lits]); return e
def neq(i,j):  # wires differ
    d=[new() for b in range(B)]
    for b in range(B):
        x,y=W[i][b],W[j][b]
        cl.append([-d[b],x,y]); cl.append([-d[b],-x,-y])
    cl.append(d)
# nonzero and distinct (0 :: x1).Nodup
for i in range(N): cl.append([W[i][b] for b in range(B)])
for i in range(N):
    for j in range(i+1,N): neq(i,j)
for k in range(10,24):
    choices=[]
    c=eqconst(k,ONES); choices.append(c)
    for a in range(k):
        for bb in range(a,k):
            for op in ('and','or'):
                s=new(); choices.append(s)
                for b in range(B):
                    x,y,z=W[a][b],W[bb][b],W[k][b]
                    if op=='and':
                        cl += [[-s,-z,x],[-s,-z,y],[-s,z,-x,-y]]
                    else:
                        cl += [[-s,z,-x],[-s,z,-y],[-s,-z,x,y]]
    cl.append(choices)
print('p cnf',nv,len(cl))
for c in cl: print(' '.join(map(str,c)),0)
