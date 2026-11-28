"""replay.py TOOLKIT_DIR BATCH.json [seconds]: replay a posted batch through the REAL watcher loop of TOOLKIT_DIR
(old or new code) with the network stubbed, and print the time from posting to each submit.

Real: the round loop, families, background jobs (bggen.py), generation (SAT or cache), local git plumbing
(PNP_REPO, a scratch clone; old code's worktrees are real too). git push and fetch are stubbed. Stubbed with fixed latencies (env, seconds):
  RP_FORMAT (formatscan.sh, 3)  RP_SURVEY (survey.py check, 2)  RP_GH (gh pr create, 3)
  RP_PUSH (network part of a git push, 2)  RP_FETCH (git fetch upstream, 3)  RP_DESK (one desk request: claim/release, 0.5;
  the watcher's own 3 s spacing between desk requests stays real). The desk is never contacted (no real leases).
BATCH.json: a list of gaps.json steps; all are 'posted' at t=0 with no PR, nobody holds them.
PNP_REPO must be a SCRATCH clone whose origin is a local bare repo: the replay really pushes to origin."""
import importlib.util, json, os, sys, time, types, threading

TKD, BATCH = sys.argv[1], sys.argv[2]
LIMIT = float(sys.argv[3]) if len(sys.argv) > 3 else 1800
L = {k: float(os.environ.get(k, d)) for k, d in
     (("RP_FORMAT", 3), ("RP_SURVEY", 2), ("RP_GH", 3), ("RP_PUSH", 2), ("RP_FETCH", 3), ("RP_DESK", 0.5))}
steps = json.load(open(BATCH))
for g in steps:
    g["pr_open"] = "0"; g["pr_numbers"] = "[]"
spec = importlib.util.spec_from_file_location("watch_under_test", os.path.join(TKD, "watch", "watch.py"))
w = importlib.util.module_from_spec(spec); spec.loader.exec_module(w)
T0 = [None]; SUB = {}; LK = threading.Lock()


def curl_json(url, timeout=60):
    if url == w.GAPS:
        return {"gaps": steps, "withdrawn": {}}
    if url == w.STATUS:                # every step is on the desk and nobody holds it (race_ok needs it listed)
        return {"gaps": [{"id": g["id"], "held": 0} for g in steps]}
    return {"state": "open"}


real_run = w.run


def run(cmd, timeout=None, **kw):
    t = time.time()
    try:
        return run1(cmd, timeout, **kw)
    finally:
        if os.environ.get("RP_DEBUG"):
            print(f"{t - T0[0]:7.1f} +{time.time() - t:5.1f} {' '.join(map(str, cmd))[:90]}", flush=True)


def run1(cmd, timeout=None, **kw):
    c0 = os.path.basename(str(cmd[0]))
    ok = types.SimpleNamespace(returncode=0, stdout="", stderr="")
    if c0 in ("formatscan.sh", "testrun.sh"):
        time.sleep(L["RP_FORMAT"]); return ok
    if any("survey.py" in str(x) for x in cmd):
        time.sleep(L["RP_SURVEY"]); ok.stdout = json.dumps({"blocking_direct_prs": []}); return ok
    if c0 == "gh":
        time.sleep(L["RP_GH"])
        gid = cmd[cmd.index("--title") + 1]
        with LK:
            SUB[gid] = time.time() - T0[0]
        ok.stdout = f"https://github.com/open-goat/pequalnp-proofs/pull/{90000 + len(SUB)}\n"; return ok   # numeric, as gh prints
    if c0 == "git" and "push" in cmd:          # network: stubbed (a local bare repo is no model of GitHub's receive)
        time.sleep(L["RP_PUSH"]); return ok
    if c0 == "git" and "fetch" in cmd:
        time.sleep(L["RP_FETCH"]); return ok
    return real_run(cmd, timeout, **kw)


def desk1(path, post=False):            # never the real desk: a replay must not take leases
    time.sleep(L["RP_DESK"])
    if path.startswith("next?"):
        return {"lease": {"id": "replay-" + path.split("gap=")[1].split("&")[0]}, "gap": {"id": path.split("gap=")[1].split("&")[0]}}
    return {"ok": True}


w.curl_json = curl_json
w.run = run
w._desk1 = desk1
w.pr_alerts = lambda state: None
w.push_status = lambda: None        # never publish replay data to the real status/alerts branch
w.gaps_etag = lambda: None          # no change ever arrives: the loop waits its normal poll time
w.self_update = lambda args: None
sys.argv = ["watch.py", "--no-update", "--no-precheck", "--no-ready"]


def stop():
    while True:
        time.sleep(2)
        with LK:
            n = len(SUB)
        if T0[0] and (n >= len(steps) or time.time() - T0[0] > LIMIT):
            res = sorted(SUB.values())
            nth = lambda k: round(res[k - 1], 1) if len(res) >= k else None
            print(json.dumps({"code": TKD, "steps": len(steps), "submitted": n,
                              "first": round(res[0], 1) if res else None, "10th": nth(10), "100th": nth(100),
                              "median": round(res[len(res) // 2], 1) if res else None,
                              "last": round(res[-1], 1) if res else None}), flush=True)
            os._exit(0)


try:                                   # the store is filled before posting (as on the PC): not part of the timing
    sys.path.insert(0, os.path.join(TKD, "watch")); import store; store.sync(force=True)
except ImportError:
    pass
_fams = w.load_families()               # warm the families' own caches (preproof fetches its ~250 branches once;
for f in _fams:                          # the long-running PC watcher has them cached): not part of the timing
    try:
        if hasattr(f, "_refresh"):
            f._refresh()
        f.match(steps[0])
    except Exception as e:
        print("warm-up", getattr(f, "NAME", f), repr(e)[:120], file=sys.stderr)
w.load_families = lambda: _fams
print("warm-up done", file=sys.stderr, flush=True)
threading.Thread(target=stop, daemon=True).start()
T0[0] = time.time()
w.main()
