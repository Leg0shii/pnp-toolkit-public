# cube table: every admissible first move of the live-set run from the two roots, solved by the DP (13 steps left)
import subprocess, json, time
base=[5521457,8532035,3227782,430348,11083800,113184,902208,13501056,15731968,5689661]
T=4095; ONES=(1<<24)-1
names={b:('x%d'%i if i<9 else 'w9') for i,b in enumerate(base)}
rp=json.load(open('aut.json'))['rowperms']
def ap(g,w):
    x=0
    for r in range(24):
        if (w>>r)&1: x|=1<<rp[g][r]
    return x
def dom(w,d): return (w&4095)&~d==0 and ((d&~w)&0xFFF000)==0
def cover(L):
    for e in range(12):
        acc=0xFFF
        for w in L:
            if (w>>e)&1: acc&=w>>12
        if acc: return False
    return True
rows=[]; seen={}
for root in (base[:9], base):
    L=list(root); n=len(L); s=14
    for i in range(n):
        for j in range(i+1,n):
            a,b=L[i],L[j]
            for op in (0,1):
                w=(a|b) if op else (a&b)
                if any(dom(w,d) for d in [0,ONES]+base+L): continue
                for ka in (0,1):
                    for kb in (0,1):
                        L2=[x for k,x in enumerate(L) if not (k==i and not ka) and not (k==j and not kb)]+[w]
                        if len(L2)>s-0: continue
                        if len(L2)>13+1: continue
                        if not cover(L2): continue
                        canon=min(tuple(sorted(ap(g,x) for x in L2)) for g in range(4))
                        desc='root%d: %s %s %s, keep %s%s'%(n,names[a],'OR' if op else 'AND',names[b],names[a]+' ' if ka else '',names[b] if kb else '')
                        if canon in seen: seen[canon][1].append(desc); continue
                        seen[canon]=[L2,[desc]]
out=[]; tot=0
for idx,(canon,(L2,descs)) in enumerate(seen.items()):
    t0=time.time()
    r=subprocess.run(['./dpC','13','-2','0','60000000',str(T)]+[str(x) for x in L2],capture_output=True,text=True,env={'OMP_NUM_THREADS':'8'}).stdout
    dt=time.time()-t0
    states=sum(int(l.split('states=')[1].split()[0]) for l in r.split('\n') if l.startswith('level'))
    res='SAT' if 'FOUND' in r else ('UNSAT' if 'done' in r else '?')
    tot+=states
    out.append('| c%03d | %s | dp (search/dpC.cpp, 13 steps, no symmetry) | %.2f s | %s (%d states) | - |'%(idx,' ; '.join(descs),dt,res,states))
open('cubes_table.md','w').write('\n'.join(out)+'\n')
print(len(out),'cubes (orbits); total states',tot,'; results:',set(l.split('|')[5].split()[0] for l in out))
