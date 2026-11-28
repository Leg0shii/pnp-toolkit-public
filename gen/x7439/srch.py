import sys,time
sys.path.insert(0,'/home/pnp/pnp-toolkit/gen')
from pnpgen import inst, search
I=inst.load(sys.argv[1]); S=search.Search(I); t=time.time()
try:
    r=S.table(); print('TABLE OK', time.time()-t, file=sys.stderr)
except Exception as e: print('FAIL',repr(e),time.time()-t, file=sys.stderr)
