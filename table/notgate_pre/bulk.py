#!/usr/bin/env python3
"""bulk.py LO HI [--dry] : for each free one-NOT 7-vertex POSITIVE step L-meta-LO..HI
(no open PR, not withdrawn, no toolkit ready/<ID> branch): generate with gen.py, compile, push via ready.sh.
Env: TK (pnp-toolkit clone, default /home/user/pnp-toolkit), PNP_TREE (default /home/user/pequalnp-proofs),
OUT (work dir, default /tmp/notgate-out), GENTIME (s, default 900), NOCOMPILE=1 (skip local compile; ready.sh still runs guards + checker)."""
import json, os, subprocess, sys, urllib.request, time
HERE = os.path.dirname(os.path.abspath(__file__))
TK = os.environ.get('TK', '/home/user/pnp-toolkit')
TREE = os.environ.get('PNP_TREE', '/home/user/pequalnp-proofs')
OUT = os.environ.get('OUT', '/tmp/notgate-out'); os.makedirs(OUT, exist_ok=True)
GENTIME = int(os.environ.get('GENTIME', '900'))
SKIP = set(os.environ.get('SKIP', '').replace(',', ' ').split())  # IDs claimed by others, e.g. 'L-meta-10464 L-meta-10484'
LEAN = '/opt/lean/lean-4.36.0-linux/bin'
def gaps():
    p = os.path.join(OUT, 'gaps.json')
    subprocess.run(['curl', '-sSf', 'https://data.pequalnp.com/data/desk/gaps.json', '-o', p], check=True)
    return p, json.load(open(p))
def free_ids(d, lo, hi):
    w = d.get('withdrawn', {})
    for x in d['gaps']:
        st = x.get('statement', ''); i = x['id']
        if not i.startswith('L-meta-'): continue
        n = int(i.split('-')[-1])
        if not (lo <= n <= hi): continue
        if 'GateOp.not → i = j' not in st or st.lstrip().startswith('¬') or 'false' in x.get('title', '').lower(): continue
        if x.get('pr_open', 0) or i in w or i in SKIP: continue
        yield (len(x.get('title','').split('edges ')[-1].split()), n, i)
def has_ready(i):
    r = subprocess.run(['git', '-C', TK, 'ls-remote', 'origin', f'refs/heads/ready/{i}'], capture_output=True, text=True)
    return bool(r.stdout.strip())
def main():
    lo, hi = int(sys.argv[1]), int(sys.argv[2]); dry = '--dry' in sys.argv
    gp, d = gaps()
    ids = [t[2] for t in sorted(free_ids(d, lo, hi))]  # fewest edges first
    print('free', len(ids), ids, flush=True)
    env = dict(os.environ, GAPS=gp, PATH=LEAN + ':' + os.environ['PATH'])
    for i in ids:
        if has_ready(i): print(i, 'SKIP ready branch exists', flush=True); continue
        M = i.replace('-', '_'); f = os.path.join(OUT, M + '.lean')
        t = time.time()
        g = subprocess.run(['timeout', str(GENTIME), 'python3', '-u', os.path.join(HERE, 'gen.py'), i, f], env=env, capture_output=True, text=True, cwd=HERE)
        if g.returncode: print(i, 'GENFAIL', (g.stderr.strip().splitlines() or ['?'])[-1], flush=True); continue
        sz = os.path.getsize(f)
        if sz > 524288: print(i, 'TOOBIG', sz, flush=True); continue
        if os.environ.get('NOCOMPILE') == '1': c = subprocess.CompletedProcess([], 0, '', '')
        else: c = subprocess.run(['timeout', '1500', 'lake', 'env', 'lean', f], env=env, capture_output=True, text=True, cwd=os.path.join(TREE, 'lean'))
        errs = [l for l in c.stdout.splitlines() if ': error' in l]
        if c.returncode or errs: print(i, 'COMPILEFAIL', c.returncode, errs[:2], flush=True); continue
        print(i, 'COMPILED', sz, 'B', int(time.time() - t), 's', flush=True)
        if dry: continue
        _, d2 = gaps()
        if i not in set(t[2] for t in free_ids(d2, lo, hi)) or has_ready(i): print(i, 'SKIP taken meanwhile', flush=True); continue
        # push as soon as ready.sh's guards pass (EARLY=1); with NOCOMPILE=1 do not wait for its official checker
        pr = subprocess.Popen(['bash', os.path.join(TK, 'worker/ready.sh'), i, f], env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, start_new_session=True)
        last = []
        for line in pr.stdout:
            last = (last + [line.rstrip()])[-3:]
            if line.startswith('READY') or line.startswith('FAIL'): break
        if os.environ.get('NOCOMPILE') == '1' and pr.poll() is None:
            import signal
            os.killpg(pr.pid, signal.SIGTERM)
        else:
            for line in pr.stdout: last = (last + [line.rstrip()])[-3:]
        pr.wait()
        print(i, 'READY.SH', last, flush=True)
main()
