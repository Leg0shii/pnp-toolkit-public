# cross-validate dpT vs plain SAT for targets (E', no indep rows) with E' a random set of edges
import random, subprocess, sys, time
exec(open('xval.py').read().split("ok=0; bad=0")[0].split("random.seed")[0])
K='/home/pnp/l651-work/src-kissat/kissat-rel-4.0.4/build/kissat'
def dp_min(T,maxs):
    for s in range(1,maxs+1):
        out=subprocess.run(['./dpT',str(s),'-1','0','30000000',str(T)],capture_output=True,text=True,env={'OMP_NUM_THREADS':'4'}).stdout
        if 'FOUND' in out: return s
    return None
def sat(n,T,tag):
    f='/tmp/claude-1000/-home-pnp/b6a59011-4e03-4b87-92b5-5484551f8c75/scratchpad/xv_%s.cnf'%tag
    cnf=subprocess.run(['python3','../sat/enc_searchT.py',str(n),str(T)],capture_output=True,text=True).stdout
    open(f,'w').write(cnf)
    t0=time.time()
    r=subprocess.run(['nice','-n','10','prlimit','--as=2000000000','timeout','1500',K,'-q',f],capture_output=True,text=True)
    return {10:'SAT',20:'UNSAT'}.get(r.returncode,'?%d'%r.returncode)+'(%.0fs)'%(time.time()-t0)
seed=int(sys.argv[1]); random.seed(seed); ok=bad=0
for trial in range(int(sys.argv[2])):
    k=random.choice([2,3,3,4,4,5])
    T=sum(1<<e for e in random.sample(range(12),k))
    m=dp_min(T,8)
    if m is None: print('target',T,'edges',k,'dp: none<=8',flush=True); continue
    if m>7: print('target',T,'edges',k,'dp_min',m,'(skipped SAT: too slow)',flush=True); continue
    res=[(n,sat(n,T,str(seed))) for n in range(max(1,m-2),m+1)]
    good = all(r.startswith('UNSAT') for n,r in res[:-1]) and res[-1][1].startswith('SAT')
    print('target',T,'edges',k,'dp_min',m,'sat',res,'OK' if good else 'MISMATCH',flush=True)
    ok+=good; bad+=(not good)
print('ok',ok,'bad',bad)
