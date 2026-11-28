"""storecheck.py: compile-check pre-solved files in the background (CACHE CHECK rule): each entry is
compiled with `lake env lean` under the CI limit (CHECK_CAP, 1200 s) and marked "check": "checked" | "failed".
Rule: checks run only in CLOUD sessions, never on the PC's watcher; results reach the PC through the
cache-* branches (index.json "check"), which store.sync() copies into the store's markers. The watcher never waits on
this: pending entries are submitted at posting all the same; failed ones are not used.

  storecheck.py store                 the watcher's store ($WATCH_STORE): marks <key>.json (one run at a time)
  storecheck.py cache DIR [workers] [STATUS.md NAME]
                                      a cache folder (index.json + <name>.lean.xz), e.g. cache/v4circ in the cloud;
                                      keeps the line "NAME total=N checked=C failed=F pending=P @HH:MM" in STATUS.md
Env: PNP_LEAN_DIR (lean/ of a pequalnp-proofs tree with the imports built), CHECK_CAP."""
import os, sys, json, lzma, re, subprocess, tempfile, time, shutil, fcntl
from concurrent.futures import ThreadPoolExecutor

LEAN_DIR = os.environ.get("PNP_LEAN_DIR", "/home/pnp/pequalnp-proofs/lean")
CAP = int(os.environ.get("CHECK_CAP", "1200"))
OKAX = {"propext", "Classical.choice", "Quot.sound"}


def compile_text(txt, timeout=CAP):
    """(ok, seconds, why). The module is read from the file's last `theorem PEqualNP.Outside.<M>`."""
    m = re.findall(r"^theorem PEqualNP\.Outside\.(\w+)", txt, re.M)
    if not m:
        return False, 0, "no main theorem"
    d = tempfile.mkdtemp(prefix="sc-")
    p = os.path.join(d, "C.lean")
    with open(p, "w") as f:
        f.write(txt + f"\n\n#print axioms PEqualNP.Outside.{m[-1]}\n")
    t = time.time()
    try:
        r = subprocess.run(["nice", "-n", "10", "lake", "env", "lean", p], cwd=LEAN_DIR, capture_output=True,
                           text=True, timeout=timeout)
        out = r.stdout + r.stderr
        ax = re.findall(r"depends on axioms: \[([^\]]*)\]", out)
        axok = "does not depend on any axioms" in out or (ax and {a.strip() for a in ax[-1].split(",")} <= OKAX)
        ok = r.returncode == 0 and ": error" not in out and "sorry" not in out and bool(axok)
        why = "" if ok else (re.findall(r"error.*", out) or [out.strip()[-150:]])[0][:150]
        return ok, round(time.time() - t), why
    except subprocess.TimeoutExpired:
        return False, round(time.time() - t), f"over {timeout} s"
    finally:
        shutil.rmtree(d, ignore_errors=True)


def _status(path, name, idx):
    v = [e for e in idx.values() if e.get("K")]
    c = sum(e.get("check") == "checked" for e in v); f = sum(e.get("check") == "failed" for e in v)
    line = f"{name} total={len(v)} checked={c} failed={f} pending={len(v) - c - f} @{time.strftime('%H:%M', time.gmtime())}"
    try:
        lines = open(path).read().splitlines()
    except OSError:
        lines = []
    lines = [l for l in lines if not l.startswith(name + " ")] + [line]
    with open(path + ".tmp", "w") as fo:
        fo.write("\n".join(lines) + "\n")
    os.replace(path + ".tmp", path)


def check_cache(d, workers=2, status=None, name=None):
    ip = os.path.join(d, "index.json")
    idx = json.load(open(ip))
    todo = [k for k, e in sorted(idx.items(), key=lambda kv: kv[1].get("K") or 0) if e.get("K") and "check" not in e]

    def one(k):
        txt = lzma.decompress(open(os.path.join(d, k + ".lean.xz"), "rb").read()).decode()
        return k, compile_text(txt)
    with ThreadPoolExecutor(workers) as ex:
        for n, (k, (ok, secs, why)) in enumerate(ex.map(one, todo)):
            idx[k].update(check="checked" if ok else "failed", csecs=secs, **({"why": why} if why else {}))
            if n % 5 == 4 or n == len(todo) - 1:
                with open(ip + ".tmp", "w") as f:
                    json.dump(idx, f, sort_keys=True)
                os.replace(ip + ".tmp", ip)
                if status:
                    _status(status, name, idx)
            print(k, ok, secs, why, flush=True)
    if status:
        _status(status, name, idx)


def check_store():
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    import store
    os.makedirs(store.STORE, exist_ok=True)
    lk = open(os.path.join(store.STORE, "_check.lock"), "a")
    try:
        fcntl.flock(lk, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError:
        return                                     # another check is running
    for f in sorted(os.listdir(store.STORE)):
        if not f.endswith(".json") or f.startswith("_"):
            continue
        mp = os.path.join(store.STORE, f)
        meta = json.load(open(mp))
        if meta.get("check") in ("checked", "failed"):
            continue
        txt = lzma.decompress(open(mp[:-5] + ".lean.xz", "rb").read()).decode()
        ok, secs, why = compile_text(txt)
        meta = json.load(open(mp))
        meta.update(check="checked" if ok else "failed", csecs=secs, **({"why": why} if why else {}))
        with open(mp + ".tmp", "w") as fo:
            json.dump(meta, fo)
        os.replace(mp + ".tmp", mp)


if __name__ == "__main__":
    if sys.argv[1] == "store":
        check_store()
    else:
        a = sys.argv[2:]
        check_cache(a[0], int(a[1]) if len(a) > 1 else 2, a[2] if len(a) > 2 else None, a[3] if len(a) > 3 else None)
