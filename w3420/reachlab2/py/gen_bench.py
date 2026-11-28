#!/usr/bin/env python3
# gen_bench.py <P> <K> <count> <offset> [res] : Lean file checking that rule P gives `res` (default 0 = pruned)
# on <count> vectors with the given K from cert/vectors_dom.txt (duplicate-free ones), starting at the <offset>-th.
import sys
P=sys.argv[1]; K=int(sys.argv[2]); cnt=int(sys.argv[3]); off=int(sys.argv[4]); res=int(sys.argv[5]) if len(sys.argv)>5 else 0
imp=sys.argv[6] if len(sys.argv)>6 else 'W3420Base'
vs=[]
for line in open('/home/pnp/pnp-desk/w3420/cert/vectors_dom.txt'):
    lhs,rhs=line.split('->'); v=list(map(int,lhs.split()))
    if v[0]!=K or int(rhs.split()[0])!=res: continue
    l=v[2:]
    if len(set(l))!=len(l): continue
    vs.append((K+len(l)-1,l))
vs=vs[off:off+cnt]
print('import %s'%imp); print('set_option profiler true'); print('set_option profiler.threshold 50')
print('namespace PEqualNP.Outside.L_meta_3420')
import os
if os.environ.get('PRELUDE'): print(open(os.environ['PRELUDE']).read())
print('def cntT (P : List Nat → Nat → Bool) (l : List (Nat × List Nat)) : Nat :=')
print('  @List.rec (Nat × List Nat) (fun _ => Nat) 0 (fun v _ ih => @Bool.rec (fun _ => Nat) ih (Nat.succ ih) (P v.2 v.1)) l')
print('set_option maxRecDepth 100000 in')
print('def vecs : List (Nat × List Nat) := [')
print(',\n'.join('  (%d, [%s])'%(k,','.join(map(str,l))) for k,l in vs))
print(']')
if P!='none':
    print('theorem bench : Nat.beq (cntT %s vecs) %d = true := by decide +kernel'%(P,len(vs) if res else 0))
print('end PEqualNP.Outside.L_meta_3420')
sys.stderr.write('%d vectors\n'%len(vs))
