import itertools, json
base=[5521457,8532035,3227782,430348,11083800,113184,902208,13501056,15731968,5689661]
rows=[frozenset(i for i in range(9) if (base[i]>>r)&1) for r in range(24)]
edges=rows[:12]; ind=rows[12:]
E=set(edges)
# check ind = all maximal independent sets
allmax=[]
for k in range(1,10):
    for S in itertools.combinations(range(9),k):
        S=frozenset(S)
        if any(e<=S for e in E): continue
        if all(any(frozenset([v,u]) in E for u in S) for v in range(9) if v not in S):
            allmax.append(S)
print(len(allmax), set(allmax)==set(ind))
auts=[]
for p in itertools.permutations(range(9)):
    if all(frozenset([p[a] for a in e]) in E for e in E):
        auts.append(p)
print(len(auts))
st=[p for p in auts if {p[0],p[3]}=={0,3}]
print(st)
out=[]
for p in st:
    rp=[]
    for r in range(24):
        img=frozenset(p[a] for a in rows[r])
        rp.append(rows.index(img))
    out.append(rp)
    # check base set preserved
    def ap(w): 
        x=0
        for r in range(24):
            if (w>>r)&1: x|=1<<rp[r]
        return x
    assert set(ap(w) for w in base)==set(base), p
    assert ap(4095)==4095
print(out)
json.dump({'perms':st,'rowperms':out},open('aut.json','w'))
