import sys,math
import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from lp import lp,load,G
gid=sys.argv[1]; Dv=int(sys.argv[2]) if len(sys.argv)>2 else 1000
n,m,K,E,R,x,v=lp(gid)
_,_,_,rows,c,rowc=load(gid)
W=[[0]*m for _ in range(n)]
for t,(i,j) in enumerate(E): W[i][j]=int(math.floor(x[t]*Dv+1e-9))
# verify
for rs,C in R:
  s=sum(W[i][j] for i in range(n) if rs>>i&1 for j in range(m) if C>>j&1); assert s<=Dv,(s)
tot=sum(map(sum,W)); assert tot>K*Dv,(tot,K*Dv)
g=G[gid]; ns=g['module']
depth=int(sys.argv[3]) if len(sys.argv)>3 else 4
def top(n,d):
  out=[]
  def term_sel(ch):  # ch: list of (i,take)
    t='∅'
    for i,tk in ch:
      if tk: t='(insert (%d : Fin %d) %s)'%(i,n,t)
    return t
  def term_c(ch):
    t='Finset.univ'
    for i,tk in ch:
      if tk: t='(%s.filter fun j => col %d j)'%(t,i)
    return t
  def rest(k): return '['+', '.join(str(x) for x in range(k,n))+']'
  cnt=[0]
  def node(ch):
    k=len(ch); name='node_'+''.join('1' if tk else '0' for _,tk in ch) if ch else 'top'
    stmt='theorem %s : wCheck %s %s %s = true :='%(name,rest(k),term_sel(ch),term_c(ch))
    if k==d:
      out.append('set_option maxRecDepth 100000 in\n'+stmt+' by decide +kernel\n')
    else:
      a=node(ch+[(k,False)]); b=node(ch+[(k,True)])
      out.append(stmt+'\n  split_step %d _ _ _ (by simpa using %s) (by simpa using %s)\n'%(k,a,b) if False else stmt+'\n  wCheck_split %d %s %s %s %s %s\n'%(k,rest(k+1),term_sel(ch),term_c(ch),a,b))
    return name
  node([])
  return '\n'.join(out)
T=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'tmpl_lp.lean')).read()
for a,b in [('@NS@',ns),('@N@',str(n)),('@M@',str(m)),('@K@',str(K)),('@ROWS@',str(rows)),('@COL@','true' if c else 'false'),('@WT@',str(W)),('@TOP@',top(n,depth)),('@ALL@','['+', '.join(map(str,range(n)))+']'),('@D@',str(Dv)),('@STMT@',g['statement'])]:
  T=T.replace(a,b)
p=os.environ.get('OUT','.')+'/%s.lean'%ns.split('.')[-1]; open(p,'w').write(T); print(p,'tot',tot,'K*D',K*Dv)
