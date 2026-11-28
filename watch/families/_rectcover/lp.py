import json,re,sys,os
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction
G={x['id']:x for x in json.load(open(os.environ.get('GAPS','/tmp/gaps.json')))['gaps']}
def load(gid):
  st=G[gid]['statement']
  n,m=map(int,re.search(r'Fin (\d+)\) × Finset \(Fin (\d+)',st).groups())
  K=int(re.search(r'L.length ≤ (\d+)',st).group(1))
  rows=eval(re.search(r'\(\((\[[\d, ]+\]) : List ℕ\)',st).group(1))
  c=re.search(r'testBit j.val = (true|false)',st).group(1)=='true'
  rowc=[(r if c else ~r)&((1<<m)-1) for r in rows]
  return n,m,K,rows,c,rowc
def maxrects(n,m,rowc):
  allc=set(); fr={(1<<m)-1}
  while fr:
    new=set()
    for C in fr:
      for i in range(n):
        d=C&rowc[i]
        if d and d not in allc: allc.add(d); new.add(d)
    fr=new
  R=[]
  for C in allc:
    rs=sum(1<<i for i in range(n) if rowc[i]&C==C)
    R.append((rs,C))
  return R
def lp(gid):
  n,m,K,rows,c,rowc=load(gid)
  E=[(i,j) for i in range(n) for j in range(m) if rowc[i]>>j&1]
  idx={e:t for t,e in enumerate(E)}
  R=maxrects(n,m,rowc)
  from scipy.sparse import coo_matrix
  ri=[];ci=[]
  for a,(rs,C) in enumerate(R):
    for i in range(n):
      if rs>>i&1:
        for j in range(m):
          if C>>j&1: ri.append(a); ci.append(idx[(i,j)])
  A=coo_matrix((np.ones(len(ri)),(ri,ci)),shape=(len(R),len(E))).tocsr()
  res=linprog(-np.ones(len(E)),A_ub=A,b_ub=np.ones(len(R)),bounds=(0,1),method='highs')
  return n,m,K,E,R,res.x,-res.fun
if __name__=='__main__':
  for gid in sys.argv[1:]:
    n,m,K,E,R,x,v=lp(gid)
    print(gid,n,m,'K',K,'LP',round(v,3),'rects',len(R),'OK' if v>K+1e-6 else '')
