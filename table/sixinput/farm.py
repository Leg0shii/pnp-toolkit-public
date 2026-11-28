#!/usr/bin/env python3
"""farm.py: the WAVE FARM (Lead delta 10). An endless loop, no agent in it.

Every 10 s it reads gaps.json. For each posted step of a fast-generator family (six-input and 8-vertex one-NOT
(team/notgate/gen8.py) first, then 7-vertex one-NOT u4, then value steps) that has NO PR, is not a store hit, has no ready/<ID> branch yet, and whose number N satisfies
zlib.crc32(str(N)) % 8 == SLOT (parity-blind: waves are all-even or all-odd), it generates the file, re-reads gaps.json to make sure there is still no PR, and pushes it with
worker/ready.sh NOCHECK=1 (the PC watcher opens the PR). Every step is tried once. JOBS (3) jobs at nice 19.

  SLOT=2 nohup python3 -u table/sixinput/farm.py > ~/farm.log 2>&1 &

Env: SLOT (required, 0-7), JOBS (3), TK (pnp-toolkit clone, default: the clone this file sits in, or
/home/user/pnp-toolkit for the team/lead copy), GEN6 (default /mnt/project-files/team/notgate/gen6.py: the newest
generator: L0=3, cubic key, mirror retry), FARM_HOME (~/farm: tried list, work files), GENTIME (300 s per step).
Log lines: PUSH / SKIP / NOGEN / FAIL with the step id, one per line."""
import importlib.util, json, os, re, subprocess, sys, threading, time, zlib
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
_tk = os.path.dirname(os.path.dirname(HERE))
SRC = os.environ.get("TK") or (_tk if os.path.exists(os.path.join(_tk, "worker", "ready.sh")) else "/home/user/pnp-toolkit")
SLOT = int(os.environ["SLOT"])
JOBS = int(os.environ.get("JOBS", "3"))
GEN6 = os.environ.get("GEN6", "/mnt/project-files/team/notgate/gen6.py")
GEN8 = os.environ.get("GEN8", "/mnt/project-files/team/notgate/gen8.py")   # 8-vertex one-NOT (live-wire)
NG8 = "At fan-in two, one NOT gate saves nothing on edges"
GEN8W = os.environ.get("GEN8W", "/mnt/project-files/team/notgate/gen8w.py")   # gen8 + smaller witnesses (witness8.json)
PRE8 = os.environ.get("PRE8", "/mnt/project-files/team/notgate/presolved8")   # w9 pre-solves (gen8 canonical key over 8!)
HOME = os.environ.get("FARM_HOME", os.path.expanduser("~/farm"))
GENTIME = int(os.environ.get("GENTIME", "300"))
GAPS = "https://data.pequalnp.com/data/desk/gaps.json"
MAXB = 524288
os.makedirs(HOME, exist_ok=True)
WORK = os.path.join(HOME, "work"); os.makedirs(WORK, exist_ok=True)
TRIED = os.path.join(HOME, f"tried_{SLOT}_v3.json")   # v3: gen8w fallback (old NOGENs tried again)
TK = os.path.join(HOME, "tk")        # the farm's own clone of the toolkit, reset to origin/main every 2 min
os.environ["WATCH_STORE"] = os.path.join(TK, "cache", "store")
os.environ.setdefault("WATCH_HOME", HOME)          # the families' own tried lists live here, not in the watcher's


def log(*a):
    print(time.strftime("%H:%M:%S", time.gmtime()), *a, flush=True)


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
    return m


_RT = {"t": 0}

def refresh(force=False):
    """Clone / reset the farm's toolkit to origin/main (code, cache/store) at most every 2 min."""
    if not force and time.time() - _RT["t"] < 120:
        return
    _RT["t"] = time.time()
    try:
        if not os.path.isdir(os.path.join(TK, ".git")):
            url = subprocess.run(["git", "-C", SRC, "remote", "get-url", "origin"], capture_output=True, text=True).stdout.strip()
            subprocess.run(["git", "clone", "-q", "--depth", "1", url, TK], timeout=300, check=True)
        subprocess.run(["git", "-C", TK, "fetch", "-q", "--depth", "1", "origin", "main"], timeout=120, check=True)
        subprocess.run(["git", "-C", TK, "reset", "-q", "--hard", "FETCH_HEAD"], timeout=120, check=True)
    except Exception as e:
        log("toolkit refresh failed", repr(e)[:150])


refresh(True)
FAM = os.path.join(TK, "watch", "families")
notgate = _load("farm_notgate", os.path.join(FAM, "notgate.py"))
value = _load("farm_value", os.path.join(FAM, "value.py"))
store = _load("farm_store", os.path.join(TK, "watch", "store.py"))


def store_hit(g):
    """An entry in cache/store (origin/main) that did not fail its check: the watcher submits it at posting."""
    refresh()
    for k in store._keys(g):
        p = os.path.join(os.environ["WATCH_STORE"], k + ".json")
        if os.path.exists(p):
            try:
                return json.load(open(p)).get("check") != "failed"
            except Exception:
                return True
    return False


# ---------- desk ----------
def gaps():
    r = subprocess.run(["curl", "-sSf", "--max-time", "20", GAPS], capture_output=True, text=True)
    return json.loads(r.stdout)["gaps"] if r.returncode == 0 else None


TAKEN = os.environ.get("TAKEN", "/mnt/project-files/team/lead/taken.txt")   # takenpub.py: steps with a PR (GitHub search)
_TK = {"t": 0, "ids": set()}

_HEAL = [0.0]
HBDIR = os.path.join(os.path.dirname(os.path.abspath(TAKEN)), "farm-hb")


def heal_taken():
    """Self-healing publisher: if the taken list is stale (its publisher died), this farm starts takenpub.py itself,
    detached. Staggered by slot so the lowest live slot takes over; takenpub exits when another copy is live."""
    try:
        with open(TAKEN) as f: age = time.time() - int(f.readline().split()[2])
    except Exception:
        age = 1e9
    if age > 90 + 15 * SLOT and time.time() - _HEAL[0] > 240:
        _HEAL[0] = time.time()
        pub = os.path.join(os.path.dirname(os.path.abspath(TAKEN)), "takenpub.py")
        subprocess.Popen(["setsid", "nohup", sys.executable, "-u", pub, "2"], stdout=open(os.path.join(HOME, "takenpub.log"), "a"),
                         stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
        log("taken.txt stale", int(min(age, 99999)), "s: started takenpub.py here")


AHEADPY = os.environ.get("AHEADPY", "/mnt/project-files/team/lead/feedahead.py")   # feed-ahead pre-solver (Lead delta 20)
_AH = [0.0]


def heal_ahead():
    """Feed-ahead pre-solve for this slot: feedahead.py work SLOT pre-solves the not-yet-posted wave in team/lead/ahead.txt
    at SCHED_IDLE (and keeps the ahead.txt scanner alive). One copy per slot and host: a second one exits at once (flock).
    AHEAD=0 turns it off."""
    if os.environ.get("AHEAD", "1") != "1" or time.time() - _AH[0] < 60 or not os.path.exists(AHEADPY):
        return
    _AH[0] = time.time()
    subprocess.Popen(["setsid", "nohup", sys.executable, "-u", AHEADPY, "work", str(SLOT)],
                     env=dict(os.environ, TK=TK, FARM_HOME=HOME, GEN6=GEN6, GEN8=GEN8, PRE8=PRE8),
                     stdout=open(os.path.join(HOME, f"feedahead_{SLOT}.log"), "a"), stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)


REOPENPY = os.path.join(os.path.dirname(os.path.abspath(TAKEN)), "reopen.py")   # rival-PR finder -> team/lead/reopen.txt
_REOP = [0.0, None]


def heal_reopen():
    """Self-healing reopen.py (one live copy across all farms): if team/lead/reopen.hb is older than 600 s (+60 s per slot,
    so the lowest live slot takes over), start `reopen.py --loop 300` here, detached. Only on hosts with git, node, curl
    and an authenticated gh. REOPEN_RUN=0 turns it off."""
    if os.environ.get("REOPEN_RUN", "1") != "1" or time.time() - _REOP[0] < 900 or not os.path.exists(REOPENPY):
        return
    if _REOP[1] is None:
        import shutil
        _REOP[1] = all(shutil.which(x) for x in ("git", "node", "curl", "gh")) and \
            subprocess.run(["gh", "auth", "status"], capture_output=True).returncode == 0
        if not _REOP[1]:
            log("reopen.py: this host lacks git/node/curl/gh auth, not hosting it")
    if not _REOP[1]:
        return
    try:
        with open(os.path.join(os.path.dirname(REOPENPY), "reopen.hb")) as f: age = time.time() - int(f.read().split()[0])
    except Exception:
        age = 1e9
    if age > 600 + 60 * SLOT:
        _REOP[0] = time.time()
        subprocess.Popen(["setsid", "nohup", sys.executable, "-u", REOPENPY, "--loop", "300"],
                         stdout=open(os.path.join(HOME, "reopen.log"), "a"), stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
        log("reopen.hb stale", int(min(age, 99999)), "s: started reopen.py here")


def taken():
    """Step ids that already have a PR per team/lead/taken.txt (ignored when its 'updated' line is > 120 s old)."""
    if time.time() - _TK["t"] < 5:
        return _TK["ids"]
    _TK["t"] = time.time()
    try:
        with open(TAKEN) as f:
            head = f.readline().split()
            if len(head) >= 3 and time.time() - int(head[2]) <= 120:
                _TK["ids"] = {l.split()[0] for l in f if l.strip()}
            else:
                _TK["ids"] = set()
    except Exception:
        _TK["ids"] = set()
    return _TK["ids"]


REOPEN = os.environ.get("REOPEN", "/mnt/project-files/team/lead/reopen.txt")  # rival finder: steps whose only PRs are dead
_RO = {"t": 0, "ids": set()}

def reopen():
    """Step ids whose only PRs are guard-refused, over 512 KiB or CI-failed: open for us despite taken.txt/pr_numbers."""
    if time.time() - _RO["t"] < 5:
        return _RO["ids"]
    _RO["t"] = time.time()
    try:
        with open(REOPEN) as f:
            _RO["ids"] = {l.split()[0] for l in f if l.strip() and not l.startswith("#")}
    except Exception:
        _RO["ids"] = set()
    return _RO["ids"]


def no_pr(g):
    if g.get("id") in reopen():
        return True
    if g.get("id") in taken():
        return False
    prs = g.get("pr_numbers") or []
    if isinstance(prs, str):
        try: prs = json.loads(prs or "[]")
        except Exception: prs = [0]
    return not g.get("pr_open") and not prs


def has_ready(gid):
    r = subprocess.run(["git", "-C", TK, "ls-remote", "origin", f"refs/heads/ready/{gid}"], capture_output=True, text=True, timeout=60)
    return bool(r.stdout.strip())


def kind(g):
    """'six' | 'u4' | 'value' | None (fast families only; positive sides only)."""
    t = g.get("title") or ""
    if t.startswith("False") or t.startswith("It is false"):
        return None
    if g.get("kind") == "value":
        return "value" if value._parse(g) else None
    t6 = store.six(g.get("statement"))
    if t6:
        T = t6[0]
        if all(not (T >> x & 1) or all(T >> (x | 1 << i) & 1 for i in range(6)) for x in range(64)):   # monotone
            return "six"
        return None
    if t.startswith(NG8) and "x : Fin 8 → Bool" in (g.get("statement") or "") and not (g.get("statement") or "").startswith("¬"):
        return "ng8"
    pe = notgate._edges(g)
    if pe and notgate.plan_u4(pe[1]):
        return "u4"
    return None


ORDER = {"ng8": 0, "six": 1, "u4": 2, "value": 3}   # ng8 before six-input leftovers (Lead 18:22)


def _tried():
    try: return set(json.load(open(TRIED)))
    except Exception: return set()


_LOCK = threading.Lock()
_BUSY = set()


def _mark(gid):
    with _LOCK:
        t = _tried(); t.add(gid)
        with open(TRIED + ".tmp", "w") as f: json.dump(sorted(t), f)
        os.replace(TRIED + ".tmp", TRIED)


# ---------- generation ----------
def gen(g, k):
    gid = g["id"]; mod = gid.replace("-", "_")
    d = os.path.join(WORK, mod); os.makedirs(d, exist_ok=True)
    gp = os.path.join(d, "gaps.json")
    with open(gp, "w") as f: json.dump({"gaps": [g]}, f)
    out = os.path.join(d, mod + ".lean")
    env = dict(os.environ, GAPS=gp, TK=TK, L0=os.environ.get("L0", "3"))
    nice = ["nice", "-n", "19", "timeout", str(GENTIME)]
    if k == "six":
        r = subprocess.run(nice + [sys.executable, GEN6, gid, out], env=env, capture_output=True, text=True)
        if r.returncode == 0 and os.path.exists(out) and os.path.getsize(out) > MAXB:
            r = subprocess.run(nice + [sys.executable, GEN6, gid, out], env=dict(env, MIRROR="1"), capture_output=True, text=True)
        if r.returncode or not os.path.exists(out):
            return None, ((r.stderr or r.stdout).strip().splitlines() or ["failed"])[-1][:120]
        return out, "ok"
    if k == "ng8":
        m = re.search(r"\(\[([0-9, ]*)\] : List ℕ\)", g.get("statement") or "")
        ne = len(m.group(1).split(",")) // 2 if m else 0
        env = dict(env, PRESOLVED=PRE8)              # gen8 looks the graph up there first: a hit takes seconds
        e2 = dict(env, PERSLICE="1", BEST="1")      # w8: 12-edge graphs / 'no plan' need per-slice bounds + best plan
        r = subprocess.run(nice + [sys.executable, GEN8, gid, out], env=e2 if ne >= 12 else env, capture_output=True, text=True)
        if (r.returncode or not os.path.exists(out)) and ne < 12:
            r = subprocess.run(nice + [sys.executable, GEN8, gid, out], env=e2, capture_output=True, text=True)
        if (r.returncode or not os.path.exists(out)) and os.path.exists(GEN8W):     # research's witness variant: last resort
            r = subprocess.run(nice + [sys.executable, GEN8W, gid, out], env=e2, capture_output=True, text=True)
        if r.returncode or not os.path.exists(out):
            return None, ((r.stderr or r.stdout).strip().splitlines() or ["failed"])[-1][:120]
        return out, "ok"
    fam = "notgate" if k == "u4" else "value"
    sp, rp = os.path.join(d, "step.json"), os.path.join(d, "result.json")
    with open(sp, "w") as f: json.dump(g, f)
    if os.path.exists(rp): os.remove(rp)
    subprocess.run(nice + [sys.executable, os.path.join(TK, "watch", "bggen.py"), fam, sp, out, rp],
                   env=dict(env, NOTGATE_LW_SECONDS="120"), cwd=TK, capture_output=True, text=True)
    try:
        res = json.load(open(rp))
    except Exception:
        return None, "no result (timeout?)"
    if not res.get("ok") or not os.path.exists(res["ok"]):
        return None, res.get("err") or "nogen"
    return res["ok"], "ok"


def job(g, k):
    gid = g["id"]
    try:
        t0 = time.time()
        path, why = gen(g, k)
        if not path:
            log("NOGEN", gid, k, why); return
        sz = os.path.getsize(path)
        if sz > MAXB:
            log("NOGEN", gid, k, "oversize", sz); return
        G = gaps()
        g2 = next((x for x in (G or []) if x["id"] == gid), None)
        if G is None or g2 is None or not no_pr(g2) or has_ready(gid):
            log("SKIP", gid, k, "PR/ready meanwhile or no longer posted"); return
        r = subprocess.run(["bash", os.path.join(TK, "worker", "ready.sh"), gid, path], env=dict(os.environ, NOCHECK="1"),
                           cwd=TK, capture_output=True, text=True, timeout=600)
        last = [l for l in (r.stdout + r.stderr).splitlines() if l.startswith(("READY", "FAIL", "REFUSED"))]
        log("PUSH" if any(l.startswith("READY") for l in last) else "FAIL", gid, k, sz, "B",
            f"{time.time() - t0:.0f}s", (last or [""])[-1][:120])
    except Exception as e:
        log("FAIL", gid, k, repr(e)[:150])
    finally:
        with _LOCK: _BUSY.discard(gid)


_MT = os.path.getmtime(__file__)
_CH = [False]


def main():
    log("farm start: slot", SLOT, "jobs", JOBS, "toolkit", TK, "from", SRC, "GEN6", GEN6)
    ex = ThreadPoolExecutor(JOBS)
    while True:
        try:
            heal_taken()
            heal_ahead()
            heal_reopen()
            try:      # liveness for the orchestrator and the Lead: team/lead/farm-hb/<slot> = epoch, host, pysat ok
                os.makedirs(HBDIR, exist_ok=True)
                with open(os.path.join(HBDIR, str(SLOT)), "w") as f:
                    f.write(f"{int(time.time())} {os.uname().nodename} pysat={'ok' if importlib.util.find_spec('pysat') else 'MISSING'}\n")
            except Exception:
                pass
            G = gaps()
            if G:
                tried = _tried()
                cands = []
                for g in G:
                    gid = g.get("id", "")
                    m = re.fullmatch(r"L-meta-(\d+)", gid)
                    if not m or zlib.crc32(m.group(1).encode()) % 8 != SLOT or gid in tried or gid in _BUSY or not no_pr(g):
                        continue
                    k = kind(g)
                    if not k:
                        continue
                    cands.append((ORDER[k], int(m.group(1)), g, k))
                cands.sort(key=lambda c: (c[0], c[1]))
                if os.environ.get('DRY') == '1':
                    log('DRY', len(cands), [(c[2]['id'], c[3], store_hit(c[2])) for c in cands[:20]]); return
                free = 0 if _CH[0] else JOBS - len(_BUSY)
                for _, _, g, k in cands:
                    if free <= 0: break
                    if store_hit(g):
                        _mark(g["id"]); log("SKIP", g["id"], k, "store hit (the watcher submits it)"); continue
                    if has_ready(g["id"]):
                        _mark(g["id"]); continue
                    _mark(g["id"])
                    with _LOCK: _BUSY.add(g["id"])
                    log("GEN", g["id"], k)
                    ex.submit(job, g, k); free -= 1
        except Exception as e:
            log("loop error", repr(e)[:200])
        time.sleep(10)
        try:
            if os.path.getmtime(__file__) != _MT:      # a new farm.py: take no new jobs, restart once the running ones end
                _CH[0] = True
                if not _BUSY:
                    log("farm.py changed: restarting"); os.execv(sys.executable, [sys.executable, "-u", __file__] + sys.argv[1:])
        except OSError:
            pass


if __name__ == "__main__":
    main()
