# cross-validate the live-set DP (dpT) against plain SAT on the literal trace statement, for random targets
import random, subprocess, sys
base=[5521457,8532035,3227782,430348,11083800,113184,902208,13501056,15731968,5689661]
ONES=(1<<24)-1
K='/home/pnp/l651-work/src-kissat/kissat-rel-4.0.4/build/kissat'
def dom(w,d): return (w&4095)&~d==0 and ((d&~w)&0xFFF000)==0
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 7)
def randtrace(n):
    t=[]
    for _ in range(200):
        if len(t)==n: break
        pool=base+t
        a,b=random.sample(pool,2)
        if t and random.random()<0.8: a=t[-1]
        w=(a&b) if random.random()<0.5 else (a|b)
        if any(dom(w,d) for d in [0,ONES]+pool): continue
        t.append(w)
    return t
def dp_min(T,maxs):
    for s in range(1,maxs+1):
        out=subprocess.run(['./dpT',str(s),'-1','0','30000000',str(T)],capture_output=True,text=True,env={'OMP_NUM_THREADS':'4'}).stdout
        if 'FOUND' in out: return s
    return None
def sat(n,T):
    cnf=subprocess.run(['python3','../sat/enc_searchT.py',str(n),str(T)],capture_output=True,text=True).stdout
    open('/tmp/claude-1000/-home-pnp/b6a59011-4e03-4b87-92b5-5484551f8c75/scratchpad/xv.cnf','w').write(cnf)
    r=subprocess.run(['nice','-n','10','prlimit','--as=2000000000','timeout','900',K,'-q','/tmp/claude-1000/-home-pnp/b6a59011-4e03-4b87-92b5-5484551f8c75/scratchpad/xv.cnf'],capture_output=True,text=True)
    return {10:'SAT',20:'UNSAT'}.get(r.returncode,'?%d'%r.returncode)
ok=0; bad=0
for trial in range(int(sys.argv[2]) if len(sys.argv)>2 else 12):
    t=randtrace(random.choice([5,6,7,8]))
    T=t[-1]
    k=dp_min(T,7)
    if k is None: print('target',T,'dp: none<=7 (trace len',len(t),') ??'); bad+=1; continue
    res=[(n,sat(n,T)) for n in range(1,k+1)]
    good = all(r=='UNSAT' for n,r in res[:-1]) and res[-1][1]=='SAT'
    print('target',T,'tracelen',len(t),'dp_min',k,'sat',res,'OK' if good else 'MISMATCH',flush=True)
    ok+=good; bad+=(not good)
print('ok',ok,'bad',bad)
