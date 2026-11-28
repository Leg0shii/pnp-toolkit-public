# Random CORRECT circuits for the target 4095 with shared gates: start from a vertex-cover style formula for the edge
# function and apply function-preserving rewrites (distributivity, absorption); common subterms are shared.
# Output: one circuit per line:  ng  (op a b)*   with node ids 0..9 = base words, 10.. = gates (op 0 = AND, 1 = OR).
import random, sys
seed=int(sys.argv[1]); N=int(sys.argv[2]); random.seed(seed)
base=[5521457,8532035,3227782,430348,11083800,113184,902208,13501056,15731968,5689661]
edges=[(0,1),(1,2),(2,3),(3,4),(0,4),(0,5),(1,6),(2,7),(3,8),(5,7),(6,8),(5,8)]
def orl(ts):
    ts=list(ts); random.shuffle(ts)
    while len(ts)>1:
        i=random.randrange(len(ts)-1) if random.random()<0.5 else 0
        a=ts.pop(i); b=ts.pop(i); ts.insert(i,('|',a,b))
    return ts[0]
def start():
    asg={}
    for (u,v) in edges:
        c=u if random.random()<0.5 else v
        asg.setdefault(c,[]).append(v if c==u else u)
    terms=[]
    for c,ns in asg.items():
        use_w9 = (c==4 and set(ns)=={0,3} and random.random()<0.7)
        inner=('v',9) if use_w9 else orl([('v',u) for u in ns])
        terms.append(('&',('v',c),inner) if random.random()<0.5 else ('&',inner,('v',c)))
    return orl(terms)
def subterms(t,acc):
    acc.append(t)
    if t[0]!='v': subterms(t[1],acc); subterms(t[2],acc)
    return acc
def rewrite(t,allsub):
    # apply one random rewrite at a random position
    if t[0]=='v' or random.random()<0.25:
        r=random.random()
        if r<0.25 and t[0]=='|' and t[2][0]=='&': return ('&',('|',t[1],t[2][1]),('|',t[1],t[2][2]))
        if r<0.5 and t[0]=='&' and t[2][0]=='|': return ('|',('&',t[1],t[2][1]),('&',t[1],t[2][2]))
        if r<0.65 and t[0]!='v': z=random.choice(allsub); return ('&',t,('|',t,z))
        if r<0.8 and t[0]!='v': z=random.choice(allsub); return ('|',t,('&',t,z))
        if t[0]!='v' and r<0.9: return (t[0],t[2],t[1])
        return t
    if random.random()<0.5: return (t[0],rewrite(t[1],allsub),t[2])
    return (t[0],t[1],rewrite(t[2],allsub))
def val(t,memo):
    if t in memo: return memo[t]
    if t[0]=='v': r=base[t[1]]
    else:
        a=val(t[1],memo); b=val(t[2],memo); r=(a&b) if t[0]=='&' else (a|b)
    memo[t]=r; return r
out=0
while out<N:
    t=start()
    for _ in range(random.randrange(0,5)): t=rewrite(t,subterms(t,[]))
    memo={}
    if val(t,memo)!=4095: continue
    # hash-cons into a DAG (commutative normalisation of operand order is NOT applied: keep as is)
    ids={}; gates=[]
    def emit(u):
        if u[0]=='v': return u[1]
        if u in ids: return ids[u]
        a=emit(u[1]); b=emit(u[2])
        if a==b: ids[u]=a; return a
        key=(u[0],a,b)
        if key in ids: return ids[key]
        gid=10+len(gates); gates.append((0 if u[0]=='&' else 1,a,b)); ids[u]=gid; ids[key]=gid; return gid
    emit(t)
    if not (1<=len(gates)<=40): continue
    print(len(gates),' '.join('%d %d %d'%g for g in gates)); out+=1
