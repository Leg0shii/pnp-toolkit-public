import sys
BASE=[5521457,8532035,3227782,430348,11083800,113184,902208,13501056,15731968,5689661]
ONES=16777215
def dom(w,d): return ((w&4095)&~d)==0 and ((d&~w)&16773120)==0
def cover(L):
    for e in range(12):
        acc=0xFFF
        for w in L:
            if (w>>e)&1: acc&=(w>>12)
        if acc: return False
    return True
def children(L,keep):
    n=len(L); c=0
    for i in range(n):
        for j in range(i+1,n):
            for op in range(2):
                w=(L[i]|L[j]) if op else (L[i]&L[j])
                if any(dom(w,d) for d in [0,ONES]+BASE+L): continue
                for kf in range(4):
                    ka=kf&1; kb=kf>>1
                    if (ka or kb) and not keep: continue
                    t=[L[k] for k in range(n) if not((k==i and not ka) or (k==j and not kb))]+[w]
                    if cover(t): c+=1
    return c
def states(N,skip=0):
    out=[]
    for ln in open('/home/pnp/pnp-desk/w3420/search/dump10.txt'):
        p=ln.split(); a=p.index('L:'); b=p.index('H:')
        out.append([int(x) for x in p[a+1:b]])
    return out[skip:skip+N]
BASEQ=sum(b<<(25*(15+k)) for k,b in enumerate([0,ONES]+BASE))
def emit(name,N,mode,skip=0):
    # mode: 'setup' | 'exp0' | 'exp1'
    S=states(N,skip)
    pre=open('pre.txt').read()+open('swar.txt').read().replace('BASEQ_LIT',str(BASEQ))
    lst='['+',\n '.join('['+','.join(map(str,L))+']' for L in S)+']'
    if mode=='setup':
        f='(fun ws => KB.withState ws (fun n P WI EI CI PW PE PC C => Nat.land (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add n P) WI) EI) CI) PW) PE) PC) C) 0))'; tot=0
    else:
        kp = mode=='exp1'
        f='(fun ws => KB.withState ws (KB.expand %s))'%('true' if kp else 'false'); tot=sum(children(L,kp) for L in S)
    body=f'''
set_option maxRecDepth 100000 in
def sts : List (List Nat) := {lst}
def tot : Nat := KB.sumL {f} sts
def chk : Bool := Nat.beq tot {tot}
'''
    if mode!='setup' and N<=20: body+='#eval tot\n'
    body+='#ktime chk\n'
    open(name,'w').write(pre+body)
    print(name,N,mode,'expected',tot)
if __name__=='__main__':
    emit(sys.argv[1],int(sys.argv[2]),sys.argv[3], int(sys.argv[4]) if len(sys.argv)>4 else 0)
