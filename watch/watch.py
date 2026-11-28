#!/usr/bin/env python3
"""watch.py: the step watcher. No AI in the loop.

Every POLL seconds it reads the public step list (gaps.json) and the desk summary (desk/status),
and for each posted step that is a CANDIDATE it tries the family generators in watch/families/.

CANDIDATE: no valid PR is open on it (gaps.json pr_open/pr_numbers; a rival over the CI size limit does not
count), weight > 1 (weight 1 = stood down). A held step (desk/status held > 0) is a candidate only when we
have a finished file for it (rule: ready/ file, pre-proof or generated file): before the push
it is claimed with desk/next?gap=<id>&have=proof (race lease, first valid proof wins); no claim, no PR.

A generator that matches writes the proof file. Then, in this order, each one a hard gate:
  1. formatscan.sh (CI's own guard + CONTRIBUTING rules, seconds)          -> else drop
  2. optional full official check (testrun.sh) for families not yet trusted -> else drop
  3. race check right before the push: step still posted, desk/step state open (or held + have=proof claim),
     no open or merged direct PR (survey.py check)                          -> else drop
  4. submit (bulk: all finished files of a round in parallel, WATCH_SUBMIT_PAR): git plumbing on a private index,
     one file, noreply identity, PR to open-goat with the Lease: line,
     then desk/release reason=submitted.
Steps no generator matches go to queue.jsonl for AI workers (worker.sh).

Modes:  --observe  only log arrivals and what happens to them (no files, no PRs)
        --dry-run  generate + check, but do not push
        (default)  submit
Files: $WATCH_HOME (default ~/pnp-desk/watch): state.json, watch.log, queue.jsonl, out/<ID>.lean
"""
import argparse, calendar, collections, importlib.util, json, os, re, subprocess, sys, time, glob, traceback, threading, tempfile, types
from concurrent.futures import ThreadPoolExecutor
import site
# modules installed with pip --user after start (user site created later) become importable
try:
    if os.path.isdir(site.getusersitepackages()) and site.getusersitepackages() not in sys.path:
        site.addsitedir(site.getusersitepackages())
except Exception:
    pass

GAPS = "https://data.pequalnp.com/data/desk/gaps.json"
STATUS = None   # GATEWAY v1: no desk-host reads; held/points come from the gaps.json mirror
TK = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HOME = os.environ.get("WATCH_HOME", os.path.expanduser("~/pnp-desk/watch"))
REPO = os.environ.get("PNP_REPO", "/home/pnp/pequalnp-proofs")   # clone with remotes origin=fork, upstream=open-goat
UP = "open-goat/pequalnp-proofs"
SESSION = os.environ.get("PNP_SESSION_URL", "")
ATTRIB = ''   # no personal names in PR bodies (project rule)


def log(*a):
    line = time.strftime("%Y-%m-%d %H:%M:%S ") + " ".join(str(x) for x in a)
    print(line, flush=True)
    with open(os.path.join(HOME, "watch.log"), "a") as f:
        f.write(line + "\n")


def _desk_host_blocked(url):
    """GATEWAY v1 (Lead 16:50 UTC 26 Nov): this process never contacts the desk host; deskgate.py on the PC is the one
    door. Any URL on that host (other than the data mirror) is refused here."""
    h = re.sub(r"^https?://([^/:]+).*", r"\1", url or "")
    return h.endswith("pequalnp.com") and h != "data.pequalnp.com"


def curl_json(url, timeout=60):
    if _desk_host_blocked(url):
        raise RuntimeError("GATEWAY v1: no desk-host request from the watcher (" + url.split("?")[0][-30:] + ")")
    r = subprocess.run(["curl", "-sSf", "--max-time", str(timeout), url], capture_output=True, text=True)
    if r.returncode:
        raise RuntimeError(f"curl {url}: {r.stderr.strip()[:200]}")
    return json.loads(r.stdout)


_CJ = {}; _CJ_LOCK = threading.Lock()
CJ_TTL = int(os.environ.get("WATCH_RACE_TTL", "15"))      # a bulk round reads gaps.json/desk status once, not per step


def curl_json_fresh(url, timeout=60):
    with _CJ_LOCK:
        t, v = _CJ.get(url, (0, None))
        if time.time() - t < CJ_TTL:
            return v
        v = curl_json(url, timeout); _CJ[url] = (time.time(), v)
        return v


def gaps_etag():
    r = subprocess.run(["curl", "-sSI", "--max-time", "20", GAPS], capture_output=True, text=True)
    m = re.search(r"(?im)^etag:\s*(\S+)", r.stdout)
    return m.group(1) if m else None


FAST_POLL = float(os.environ.get("WATCH_FAST_POLL", "10"))   # Lead 16:12: 10 s (was 1 s)   # Lead 14:12: conditional GET of gaps.json every 1 s
_GAPS_STOP = {"until": 0.0, "slow": False}               # after a 429/403: no gaps read for 5 min, then 15 s polls


def gaps_cond(etag):
    """ONE conditional GET of gaps.json (Lead 14:12 UTC 26 Nov: the host answers If-None-Match with 304 in 0.2 s, no
    body; only the PC listing poller and w12 poll at 1 s). Returns (http code, etag, parsed json or None). A 429 or
    403 stops the fast polling (5 min without any gaps read, then every 15 s until the watcher restarts) and alerts."""
    if time.time() < _GAPS_STOP["until"]:
        return "stopped", etag, None
    d = os.path.join(HOME, "out"); os.makedirs(d, exist_ok=True)
    body, hdr = os.path.join(d, "gaps.body"), os.path.join(d, "gaps.hdr")
    tmp = body + ".tmp"          # Lead 05:37 UTC 27 Nov: atomic for every reader (nofile_pc read a half-written body)
    cmd = ["curl", "-sS", "--max-time", "30", "-D", hdr, "-o", tmp, "-w", "%{http_code}"]
    if etag:
        cmd += ["-H", f"If-None-Match: {etag}"]
    r = subprocess.run(cmd + [GAPS], capture_output=True, text=True)
    code = r.stdout.strip()
    if code in ("429", "403"):
        _GAPS_STOP.update(until=time.time() + 300, slow=True)
        why = f"gaps.json answered {code} to the 1 s conditional poll: fast polling stopped (5 min none, then 15 s)"
        log("GAPS-THROTTLE", why)
        try:
            with open(os.path.join(HOME, "alerts.jsonl"), "a") as f:
                f.write(json.dumps({"t": time.strftime("%Y-%m-%d %H:%M:%S"), "kind": "GAPS-THROTTLE", "why": why}) + "\n")
        except OSError:
            pass
        return code, etag, None
    if code != "200":
        return code, etag, None
    try:
        json.load(open(tmp))           # only a complete, parseable export replaces the shared copy
        os.replace(tmp, body)
    except (OSError, ValueError):
        return "bad", etag, None
    try:
        m = re.search(r"(?im)^etag:\s*(\S+)", open(hdr, errors="replace").read())
        return code, (m.group(1) if m else None), json.load(open(body))
    except (OSError, ValueError):
        return "bad", etag, None


def wait_gaps_change(total, step=5):
    """Sleep up to `total` seconds, but return as soon as gaps.json changes. A conditional request every
    `step` seconds: an unchanged file answers 304 with no body, so this costs the site almost nothing."""
    end = time.time() + total
    etag = gaps_etag()
    while time.time() < end:
        time.sleep(min(step, max(0, end - time.time())))
        if not etag:
            continue
        r = subprocess.run(["curl", "-s", "-o", "/dev/null", "-w", "%{http_code}", "--max-time", "10",
                            "-H", f"If-None-Match: {etag}", GAPS], capture_output=True, text=True)
        if r.stdout.strip() == "200":
            return True
    return False


def load_families():
    fams = []
    for p in sorted(glob.glob(os.path.join(TK, "watch", "families", "*.py"))):
        if os.path.basename(p).startswith("_"):
            continue
        spec = importlib.util.spec_from_file_location("fam_" + os.path.basename(p)[:-3], p)
        m = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(m)
        fams.append(m)
    return fams


_OVERSIZE = {}            # (pr number, step id) -> (oversized?, time checked)
_OVERSIZE_BUDGET = [0]   # new lookups left in this round (each is 2+ GitHub API calls)


def _all_rivals_oversized(g):
    """Rule: a rival PR whose proof file is over the CI size limit (524288 bytes) cannot merge, so it is
    not a hold. True only if EVERY PR listed on the step is such a PR. Cached per PR for 10 min; at most a few
    new lookups per round, unknown = still a hold."""
    prs = g.get("pr_numbers") or []
    if isinstance(prs, str):
        try:
            prs = json.loads(prs or "[]")
        except Exception:
            return False
    if not prs:
        return False
    sys.path.insert(0, os.path.join(TK, "survey"))
    import survey as _sv
    now = time.time()
    for n in prs:
        c = _OVERSIZE.get((n, g["id"]))
        if c is None or now - c[1] > 1800:
            if _OVERSIZE_BUDGET[0] <= 0 or not _rival_token():
                return False
            _OVERSIZE_BUDGET[0] -= 1
            # not a hold: not yet ACCEPTED by CI (pending/failed/refused), or over the size limit (project rules)
            c = _OVERSIZE[(n, g["id"])] = ((not _sv.pr_accepted(n)) or _sv.pr_oversized(n, g["id"]), now)
        if not c[0]:
            return False
    return True


_TAKEN = {"t": 0.0, "since": 0.0, "prs": {}, "lock": threading.Lock()}   # number -> (step id, created ts, ours)


def _taken_refresh():
    """Lead 4c: ONE shared GitHub search for repo PRs created in the last 2 h, at most every 20 s, cached for all
    steps (gaps.json pr_numbers lags up to 20 min in a wave). Incremental after the first fetch (created since the
    last fetch minus 2 min), so it stays far under the search API's 30/min. Closed-unmerged PRs do not count."""
    with _TAKEN["lock"]:
        if time.time() - _TAKEN["t"] < 20:
            return
        _TAKEN["t"] = time.time()
        since = max(time.time() - 7200, (_TAKEN["since"] or 0) - 120)
        q = f"repo:{UP} is:pr created:>=" + time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(since))
        got = 0
        for page in range(1, 11):
            r = run(["gh", "api", "-X", "GET", "search/issues", "-f", f"q={q}", "-f", "per_page=100", "-f", f"page={page}",
                     "--jq", ".items[] | [.number, .title, .user.login, .state, (.pull_request.merged_at // \"\"), .created_at] | @tsv"],
                    timeout=60)
            if r.returncode:
                break
            rows = [l.split("\t") for l in r.stdout.splitlines() if l.strip()]
            for n, title, login, st, merged, created in rows:
                m = re.search(r"L-meta-\d+", title)
                if not m:
                    continue
                if st == "closed" and not merged:
                    _TAKEN["prs"].pop(int(n), None); continue
                _TAKEN["prs"][int(n)] = (m.group(0), created, login == "Leg0shii", bool(merged))
            got += len(rows)
            if len(rows) < 100:
                break
        _TAKEN["since"] = time.time()
        cut = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(time.time() - 7200))
        for n in [n for n, v in _TAKEN["prs"].items() if v[1] < cut]:
            _TAKEN["prs"].pop(n, None)
        _TAKEN["steps"] = {}
        for n, v in _TAKEN["prs"].items():
            sid, created, ours = v[0], v[1], v[2]; merged = v[3] if len(v) > 3 else False
            _TAKEN["steps"].setdefault(sid, []).append((n, ours, merged))


RIVAL_GRACE = float(os.environ.get("WATCH_RIVAL_GRACE", "0"))   # 30 = a young rival PR is no skip; held at 0 on the PC: no blind backup PRs


def _pr_age(n):
    """Seconds since PR n was opened (shared search cache), None if unknown."""
    v = _TAKEN["prs"].get(int(n)) if str(n).isdigit() else None
    if not v:
        return None
    try:
        return time.time() - calendar.timegm(time.strptime(v[1], "%Y-%m-%dT%H:%M:%SZ"))
    except (ValueError, TypeError):
        return None


def _young(n):
    a = _pr_age(n)
    return a is not None and a < RIVAL_GRACE


def rival_recent(gid):
    """True if a rival (not us) opened a PR on gid in the last 2 h (shared search cache) and that PR is at least
    RIVAL_GRACE s old (Lead 14:12: we merged 19684, 19707, 19708 from second place, 2-5 s behind)."""
    try:
        _taken_refresh()
    except Exception:
        pass
    return any(not e[1] and not _young(e[0]) for e in (_TAKEN.get("steps") or {}).get(gid, []))


def _pr_open(g):
    """Some PR is listed on the step (gaps.json), or a rival opened one in the last 2 h (search cache, no lag).
    Value steps carry strings ("0", "[]")."""
    if rival_recent(g.get("id", "")):
        return True
    po, pn = g.get("pr_open"), g.get("pr_numbers")
    if isinstance(pn, str):
        try:
            pn = json.loads(pn or "[]")
        except Exception:
            pn = [pn]
    if pn and all(_young(n) for n in pn):
        return False                     # only PRs younger than RIVAL_GRACE: still ours to file (Lead 14:12)
    return bool(pn) or str(po or "0").strip() not in ("0", "", "False", "false")


HELD_OK = os.environ.get("WATCH_HELD_OK", "1") != "0"     # 0 = old rule (never held steps)
HANDLE = os.environ.get("PNP_HANDLE", "Leg0shii")
_LEASE = {}          # gid -> lease id from the have=proof claim (race_ok -> submit)
_HOLDERS = {}         # gid -> gaps.json holders_now (fast lane, every new file)
HELD_SKIP = os.environ.get("WATCH_HELD_SKIP", "1") == "1"   # Lead 14:22: no new PR on a step another agent holds


def held_by_other(gid, lease=None):
    """Lead 14:22 SAFETY: gaps.json says someone holds the step and we hold no lease on it -> no new PR."""
    return HELD_SKIP and (_HOLDERS.get(gid) or 0) > 0 and not (lease or _LEASE.get(gid) or gid in globals().get("_ASKED", {}))


def is_held(g, held):
    """Value steps (kind 'value', lane atlas) are not desk steps: never held at the desk."""
    return held.get(g["id"], 0 if g.get("kind") == "value" else 1) != 0


# GitHub budget (Lead 19:50 UTC 26 Nov): the rival verdict lookups (survey pr_accepted = 1 GraphQL, pr_oversized = REST
# pulls/files) burned about 92 core requests a minute for an hour. At most RIVAL_RPM lookups a minute in total; over the
# budget a rival counts as a hold (no PR), which is the safe side.
RIVAL_RPM = int(os.environ.get("WATCH_RIVAL_RPM", "10"))     # each lookup is 2 GitHub calls -> about 20 a minute
_RIV = {"t": [], "lock": threading.Lock()}


def _rival_token():
    with _RIV["lock"]:
        now = time.time(); _RIV["t"] = [t for t in _RIV["t"] if now - t < 60]
        if len(_RIV["t"]) >= RIVAL_RPM:
            return False
        _RIV["t"].append(now)
        return True


def prefetch_rivals(gaps, held, state):
    """Fill the rival cache (_OVERSIZE) for every unheld step with listed PRs, 8 lookups at a time, newest steps first."""
    sys.path.insert(0, os.path.join(TK, "survey"))
    import survey as _sv
    import concurrent.futures as _cf
    now = time.time(); todo = []
    for g in sorted(gaps, key=lambda g: -state["seen"].get(g["id"], 0)):
        if is_held(g, held) and not HELD_OK or int(g.get("weight") or 0) <= 1 or not _pr_open(g):
            continue
        prs = g.get("pr_numbers") or []
        if isinstance(prs, str):
            try:
                prs = json.loads(prs or "[]")
            except Exception:
                continue
        for n in prs:
            c = _OVERSIZE.get((n, g["id"]))
            if c is None or now - c[1] > 1800:
                todo.append((n, g["id"]))
    todo = [k for k in todo[:RIVAL_RPM] if _rival_token()]    # Lead 19:50: within the shared GitHub budget
    if not todo:
        return
    def one(k):
        n, gid = k
        return k, ((not _sv.pr_accepted(n)) or _sv.pr_oversized(n, gid))
    with _cf.ThreadPoolExecutor(2) as ex:
        for k, v in ex.map(one, todo):
            _OVERSIZE[k] = (v, time.time())


_FOFF = {"t": 0.0, "names": set()}


def families_off():
    """Lead 06:57 UTC 28 Nov: families named in $WATCH_HOME/families_off (one per line or comma separated, read live
    every 10 s) never match a step, so they start nothing new and file nothing new. No file = all families on."""
    if time.time() - _FOFF["t"] > 10:
        _FOFF["t"] = time.time()
        try:
            _FOFF["names"] = set(open(os.path.join(HOME, "families_off")).read().replace(",", " ").split())
        except OSError:
            _FOFF["names"] = set()
    return _FOFF["names"]


def _try(f, g):
    """A family predicate that raises (e.g. a 7-vertex canon on an 8-vertex step) counts as no match."""
    if getattr(f, "__globals__", {}).get("NAME") in families_off():
        return False
    try:
        return f(g)
    except Exception:
        return False


_OURS = {"t": 0.0, "ids": set()}


def our_open_steps():
    """Cloud backup only: step ids of our own open PRs (one paginated query, refreshed every 5 min), so a backup that
    starts without the PC's state does not re-generate and race-check every step the PC already submitted."""
    if time.time() - _OURS["t"] > 300:
        r = run(["gh", "pr", "list", "--repo", UP, "--author", HANDLE, "--state", "open", "--limit", "5000",
                 "--json", "headRefName"], timeout=300)
        if r.returncode == 0:
            _OURS["ids"] = {p["headRefName"] for p in json.loads(r.stdout)}
            _OURS["t"] = time.time()
    return _OURS["ids"]


# Lead (19:09 UTC): per-wave split between PC and cloud opener: (lo, hi, mod, ours) = the PC takes ids in [lo, hi]
# with id % mod == ours; the rest of that range belongs to the cloud. WATCH_SPLIT="lo:hi:mod:ours,..." overrides.
SPLIT = [tuple(int(x) for x in t.split(":")) for t in os.environ.get("WATCH_SPLIT", "15077:16076:4:1").split(",") if t]


def _two_ends(gs):
    """Lead 14:12 filing order: steps without a rival PR first, taken from both ends at once (newest id downward and
    lowest id upward, alternating); steps with a rival PR last. Library hits all go to the pool at once anyway."""
    def key(g):
        m = re.search(r"(\d+)$", g.get("id", ""))
        return int(m.group(1)) if m else 0
    free = sorted([g for g in gs if not _pr_open(g)], key=key)
    rest = sorted([g for g in gs if _pr_open(g)], key=key, reverse=True)
    out, lo, hi = [], 0, len(free) - 1
    while lo <= hi:
        out.append(free[hi]); hi -= 1
        if lo <= hi:
            out.append(free[lo]); lo += 1
    return out + rest


def wave_rank(gid):
    """Lead 19:25 UTC: in wave6c the middle blocks have the most free steps: 15100-15799 first, then 158xx, 159xx,
    160xx, then the rest. Lower = earlier."""
    m = re.search(r"L-meta-(\d+)$", gid or ""); n = int(m.group(1)) if m else 0
    if 15077 <= n <= 16076:
        return (0, abs(n - 15600))          # Lead 19:26 UTC: middle out (rivals sweep from both ends)
    return (1, -n)


_TT = {"t": 0.0, "ids": set()}


def taken_txt():
    """Second source (Lead): step ids in toolkit status/taken taken.txt when that file is under 120 s old (20 s cache)."""
    if time.time() - _TT["t"] < 20:
        return _TT["ids"]
    _TT["t"] = time.time()
    try:
        if run(["git", "-C", TK, "fetch", "-q", "origin", "status/taken"], timeout=60).returncode == 0:
            txt = run(["git", "-C", TK, "show", "FETCH_HEAD:taken.txt"]).stdout
            m = re.match(r"# updated (\d+)", txt)
            if m and time.time() - int(m.group(1)) < 120:
                _TT["ids"] = {l.split()[0] for l in txt.splitlines()[1:] if l.startswith("L-meta-") and len(l.split()) > 2
                              and l.split()[2] != "Leg0shii"}
            else:
                _TT["ids"] = set()
    except Exception:
        pass
    return _TT["ids"]


def in_wave(gid):
    m = re.search(r"L-meta-(\d+)$", gid or "")
    return bool(m) and any(lo <= int(m.group(1)) <= hi for lo, hi, _, _ in SPLIT)


def ours_by_split(gid):
    m = re.search(r"L-meta-(\d+)$", gid or "")
    if not m:
        return True
    n = int(m.group(1))
    for lo, hi, mod, mine in SPLIT:
        if lo <= n <= hi:
            return n % mod == mine
    return True


_SPLIT_SEEN = {}


def push_ready(gid, path):
    """Hand a finished file to the cloud opener: branch ready/<gid> on the toolkit holding ready/<module>.lean
    (the fork mirror then copies it to the fork, where the cloud workflow opens the PR)."""
    mod = os.path.basename(path)[:-5]
    blob = run(["git", "-C", TK, "hash-object", "-w", path]).stdout.strip()
    sub = subprocess.run(["git", "-C", TK, "mktree"], input=f"100644 blob {blob}\t{mod}.lean\n", capture_output=True, text=True).stdout.strip()
    tree = subprocess.run(["git", "-C", TK, "mktree"], input=f"040000 tree {sub}\tready\n", capture_output=True, text=True).stdout.strip()
    env = dict(os.environ, GIT_AUTHOR_NAME="Leg0shii", GIT_COMMITTER_NAME="Leg0shii",
               GIT_AUTHOR_EMAIL="46093332+Leg0shii@users.noreply.github.com", GIT_COMMITTER_EMAIL="46093332+Leg0shii@users.noreply.github.com")
    c = run(["git", "-C", TK, "commit-tree", tree, "-m", f"ready {gid} (PC store hit, cloud's share of the split)"], env=env).stdout.strip()
    ok = bool(c) and run(["git", "-C", TK, "push", "-q", "origin", f"{c}:refs/heads/ready/{gid}"], timeout=120).returncode == 0
    log("SPLIT-HANDOFF" if ok else "SPLIT-HANDOFF-FAIL", gid, "ready/ for the cloud opener")
    return ok


def candidate(g, held, have=False):
    gid0 = g.get("id")
    if not ours_by_split(gid0):
        # the cloud's share: ours anyway if it still has no PR from us 90 s after we first saw it (safety net)
        t0 = _SPLIT_SEEN.setdefault(gid0, time.time())
        if time.time() - t0 < 90:
            return False
    """have: we have (or a family will write) a finished file, so a held step may be claimed with have=proof."""
    if (is_held(g, held) and not (have and HELD_OK)) or int(g.get("weight") or 0) <= 1:
        return False
    if BACKUP and g["id"] in our_open_steps():
        return False
    if not _pr_open(g):
        return True
    return _all_rivals_oversized(g)


def run(cmd, timeout=None, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, **kw)


_DESK_LOCK = threading.Lock(); _DESK_T = [0.0]


os.environ.setdefault("DESKGUARD_REPO", TK)          # Lead 4c: team-wide lock refs claim/<step>, deskpause/<epoch>
sys.path.insert(0, os.path.join(TK, "watch"))
import deskguard as _dg                              # noqa: E402
_DESK_PAUSE = [float(os.environ.get("WATCH_DESK_PAUSE_UNTIL", "0") or 0)]   # unix time; no desk request before it
LEASE_FIRST = os.environ.get("WATCH_LEASE_FIRST", "1") == "1"   # Lead 15:10: claim BEFORE the PR (tools/pnp.sh submit); refused = no PR
LATE_LEASE = os.environ.get("WATCH_LATE_LEASE", "1") == "1"   # Lead 13:37: unheld steps: PR first, claim after it
LEASES_ON = os.environ.get("WATCH_LEASES", "1") == "1"     # leases on for the PC (deskguard)
LEASE_MAX = int(os.environ.get("WATCH_LEASE_MAX", "3"))
_HELD_NOW = set()         # leases we hold right now (claimed, not yet released)
_SLOT_OF = {}             # lease id -> team-wide deskguard slot ref (audit B)
_CLAIMED = set()          # steps we already claimed once (never twice: the desk paused us for repeats)
_FINAL = set()            # steps the desk answered 410 for (proved first): final
_BUS_SEEN = set()         # gaps.json ids at the last read (comms bus channel gaps)
_LAST_CLAIM = [0.0]       # time of our last claim desk call (watchdog)
_ALERT_PUB = {}           # bus alert key -> last publish time (dedupe, comms 16:12)
_ASKED = {}               # desk/next trial (asknext.py, WATCH_ASK=1 only): step handed to us -> its lease id
_RELEASE_HOOKS = []       # called as f(lease, reason) after every release (asknext frees its hold refs)
def ask_live():
    """desk/next trial switch, read live: WATCH_ASK=1, or the file $WATCH_HOME/ask_on (written only on an explicit go). A file ask_off (trial stop) always wins inside asknext."""
    return ASK_ON or os.path.exists(os.path.join(HOME, "ask_on"))


ASK_ON = os.environ.get("WATCH_ASK", "0") == "1"   # desk/next trial: OFF until the Lead's written OK (4c pre-check 14:00)


def _desk_paused():
    try:                  # a pause noted by anyone: /home/pnp/pnp-desk/watch/desk_pause_until (unix time)
        _DESK_PAUSE[0] = max(_DESK_PAUSE[0], float(open(os.path.join(HOME, "desk_pause_until")).read().strip() or 0))
    except (OSError, ValueError):
        pass
    return time.time() < _DESK_PAUSE[0]


GATE_WAIT = float(os.environ.get("WATCH_GATE_WAIT", "55"))   # the gate never sends a claim 50 s after its epoch   # GATEWAY 4: lease ok within 60 s, else the unleased branch


def _desk(path, post=False):
    """GATEWAY v1 client: the claim or release goes to deskgate over the bus (desk-req), the answer comes on desk-rep.
    Returns a dict shaped like the old desk answer: {lease:{id}, gap:{id}} on ok, else {error: ...} where every error
    starts with 'deskguard gate' so callers do not treat it as a desk answer (lf_case: held -> no PR, else bare)."""
    m = re.match(r"next\?.*\bgap=([A-Za-z0-9-]+)", path)
    r = re.match(r"release\?lease=([A-Za-z0-9-]+)", path)
    if m:
        gid, req = m.group(1), f"claim {m.group(1)} pc {time.time():.1f}"
    elif r:
        gid = next((g for g, l in list(_LEASE_OF.items()) if l == r.group(1)), None)
        if not gid:
            return {"error": "deskguard gate: release of an unknown lease"}
        req = f"release {gid} {r.group(1)} pc"
    else:
        return {"error": "deskguard gate: operation not in GATEWAY v1"}
    try:
        with open(os.path.join(HOME, "desk_ledger.jsonl"), "a") as f:
            f.write(json.dumps({"t": time.strftime("%Y-%m-%d %H:%M:%S"), "gate": req.split()[0], "id": gid}) + "\n")
    except OSError:
        pass
    ans = _gate_ask(req, gid, GATE_WAIT)
    p = (ans or "").split()
    cls = p[2] if len(p) >= 3 else "timeout"
    if cls == "ok" and len(p) >= 4:
        _LEASE_OF[gid] = p[3]
        return {"lease": {"id": p[3]}, "gap": {"id": gid}}
    if cls == "released":
        return {"ok": True}
    if cls == "gone":
        return {"_gone": True, "error": "deskguard gate: gone (proved first or closed)"}
    if cls == "held":
        return {"error": "deskguard gate: held by another agent"}
    return {"error": f"deskguard gate: {cls}"}


_LEASE_OF = {}


def _gate_ask(req, gid, wait):
    """Publish one request on desk-req and wait for `lease <gid> ...` on desk-rep (SSE). None on timeout or no bus."""
    try:
        sys.path.insert(0, os.path.join(TK, "watch"))
        import bus as _b
    except Exception:
        return None
    out, ready = [None], threading.Event()

    def listen():
        try:
            resp = _b._req("/subscribe/desk-rep", stream=True, timeout=wait + 5)
            ready.set()
            t_end = time.time() + wait
            for raw in resp:
                line = raw.decode(errors="replace")
                mm = re.search(r"lease " + re.escape(gid) + r" [a-z]+( [A-Za-z0-9-]+)?", line)
                if mm:
                    out[0] = mm.group(0); return
                if time.time() > t_end:
                    return
        except Exception:
            pass
        finally:
            ready.set()
    th = threading.Thread(target=listen, daemon=True); th.start()
    ready.wait(10)
    try:
        _b.pub("desk-req", req)
    except BaseException:
        return None
    th.join(wait)
    return out[0]


STOP_URL = os.environ.get("WATCH_STOP_URL", "https://raw.githubusercontent.com/open-goat/pequalnp-proofs/main/STOP")
_STOP = {"t": 0.0, "on": False}
_STOP_LOCK = threading.Lock()


def stopped():
    """Kill switch (Lead D7): while the upstream repo has a STOP file at main, no PR and no lease.
    Checked at most once a minute (cached); a failed check keeps the last answer."""
    with _STOP_LOCK:
        if time.time() - _STOP["t"] < 60:
            return _STOP["on"]
        _STOP["t"] = time.time()
        r = subprocess.run(["curl", "-sS", "-o", "/dev/null", "-w", "%{http_code}", "--max-time", "10", STOP_URL],
                           capture_output=True, text=True)
        code = r.stdout.strip()
        on = code == "200" if code in ("200", "404") else _STOP["on"]
        if on != _STOP["on"] or (on and code == "200"):
            log("STOP" if on else "STOP-CLEARED", STOP_URL, "http", code)
            if on and not _STOP["on"]:     # alerts.jsonl once per STOP, the log line every minute
                try:
                    with open(os.path.join(HOME, "alerts.jsonl"), "a") as f:
                        f.write(json.dumps({"t": time.strftime("%Y-%m-%d %H:%M:%S"), "kind": "STOP",
                                            "why": "STOP file on upstream main: no PRs, no leases"}) + "\n")
                except OSError:
                    pass
        _STOP["on"] = on
        return on


def _desk_terms(d):
    """level, kind, points and the race flag of a desk answer (wherever the desk puts them)."""
    le = d.get("lease") if isinstance(d.get("lease"), dict) else {}
    gp = d.get("gap") if isinstance(d.get("gap"), dict) else {}
    te = le.get("terms") if isinstance(le.get("terms"), dict) else {}
    out = {}
    for k in ("level", "kind", "points", "price", "race"):
        for src in (te, le, gp, d):
            if k in src and not isinstance(src[k], (dict, list)):
                out[k] = src[k]; break
    return out


_POINTS = {}     # desk price per step (desk/status "points"), filled by the status reads
_HELD = {}       # desk/status "held" per step from the same reads (one read per round, never per step)


def rate_prio(gid, backup):
    """Lead 09:50 queue order for the claim tokens: no rival PR and desk price >= 100 first (2), other fresh steps (1),
    backups onto an invalid rival PR last (0)"""
    return 0 if backup else (2 if _POINTS.get(gid, 0) >= 100 else 1)


def claim(gid, prio=2, wait=None):
    """Race lease for a finished proof (join.txt: desk/next?gap=<id>&have=proof, even if someone holds it).
    Returns (lease id or None, why). wait: seconds to wait for a rate token (default WATCH_RATE_WAIT, 45)."""
    if stopped():
        return None, "STOP file on upstream main"
    if gid in _CLAIMED or gid in _FINAL:
        return None, "already claimed once" if gid in _CLAIMED else "410: proved first"
    if _desk_paused():
        return None, "desk paused"
    w = []
    old = _dg.lease_of(gid)              # a lease another machine of ours recorded: reuse it, no token, no desk call
    if old:
        _CLAIMED.add(gid)
        return old, "reused the lease recorded on claim/" + gid
    # GATEWAY v1: no caller rate token (leaserate); the request budget lives in deskgate only
    if not _dg.acquire(gid, w):          # team-wide: exactly one machine may call the desk for this step
        _CLAIMED.add(gid)
        old = _dg.lease_of(gid)          # audit D: our own earlier claim (cloud opener or a retry): reuse its lease
        if old:
            return old, "reused the lease recorded on claim/" + gid
        return None, "deskguard: " + (w[0] if w else "refused")
    _CLAIMED.add(gid)
    _LAST_CLAIM[0] = time.time()         # the BATCH-NO-ASK watchdog counts a lease-first claim as acting on a batch
    d = _desk(f"next?handle={HANDLE}&gap={gid}&have=proof&another=1")
    if isinstance(d, dict) and not d.get("error", "").startswith(("desk paused", "deskguard")) and not _dg.check_answer(d, "claim"):
        # audit A: pause / warning / an answer without a lease that is not a known harmless refusal: shared pause 15 min
        _DESK_PAUSE[0] = max(_DESK_PAUSE[0], time.time() + 900)
        log("DESK-PAUSE", "fail closed on claim answer", json.dumps(d)[:160])
        return None, "claim answer not understood: desk calls stopped 15 min"
    if isinstance(d, dict) and d.get("_gone"):
        _FINAL.add(gid)
        return None, "410: proved first (final)"   # another=1: up to five held at once
    # no retry on "too many requests": a repeated request extends the desk's pause
    le = d.get("lease"); gp = d.get("gap") or {}
    lid = le.get("id") if isinstance(le, dict) else le
    log("DESK-ANSWER", gid, json.dumps(_desk_terms(d)) if isinstance(d, dict) else "?")
    if not lid or (isinstance(gp, dict) and gp.get("id") not in (None, gid)):
        return None, "claim refused: " + json.dumps(d)[:200]
    _dg.record_lease(gid, lid, (le.get("terms") or {}) if isinstance(le, dict) else None)
    return str(lid), "claimed" + (" (race)" if isinstance(le, dict) and (le.get("terms") or {}).get("race") else "")


# a raised leaserate applies to the 8x8 wave (L-meta-19710 and
# up, later rungs included); every other step keeps RATE_BASE through rate_take(cap=)
RATE_BASE = int(os.environ.get("WATCH_RATE_BASE", "4"))
WAVE8_MIN = int(os.environ.get("WATCH_WAVE8_MIN", "19710"))


LF_WAIT = float(os.environ.get("WATCH_LF_WAIT", "15"))    # GATEWAY 4: slot 15 s + gate 45 s = lease ok within 60 s   # lease rule: token wait 3 min
_LF_HELD = re.compile(r"gets a head start|was handed this step|bring your proof back|held by another|another handle|"
                      r"at most one handle|retry_after", re.I)


def lf_case(why):
    """Lease rule (= upstream tools/pnp.sh submit): sort a lease-first claim that got
    no lease. held = another agent holds the step (head start / retry_after_s): NO PR. stop = a pause, warning or an
    answer not understood, a STOP file or our desk pause: NO PR, desk calls stop as audited. final = proved first: NO
    PR. bare = any other refusal (cap, not open yet, reserved, desk unreachable, no token or slot after LF_WAIT, our own
    earlier claim without a lease): the PR goes out WITHOUT a lease at once if no rival PR is on the step."""
    w = why or ""
    if w.startswith("claim refused") and _LF_HELD.search(w):
        return "held"
    if w.startswith("STOP"):             # GATEWAY 4: only the STOP file stops filing; a pause or a closed gate
        return "stop"                    # goes straight to the unleased branch (no rival PR, no holder)
    if w.startswith("410") or "proved first" in w:
        return "final"
    return "bare"


def mirror_held(gid):
    """GATEWAY 4: someone holds the step now (gaps.json held_now / holders_now). Unknown = held (fail closed)."""
    try:
        g = next((x for x in curl_json_fresh(GAPS, 60)["gaps"] if x["id"] == gid), None)
    except Exception:
        return True
    return bool(g and (g.get("held_now") or (g.get("holders_now") or 0) > 0))


def rival_pr(gid):
    """A PR not ours is on the step: gaps.json pr_numbers (any age) or a rival opened one in the last 2 h."""
    if rival_recent(gid):
        return True
    try:
        g = next((x for x in curl_json_fresh(GAPS, 60)["gaps"] if x["id"] == gid), None)
    except Exception:
        return True                      # cannot tell: no PR without a lease (fail closed)
    pn = (g or {}).get("pr_numbers") or []
    if isinstance(pn, str):
        try:
            pn = json.loads(pn or "[]")
        except Exception:
            pn = [pn]
    return any(not _own_pr(n) for n in pn)


def _unleased(gid, why):
    try:
        with open(os.path.join(HOME, "unleased.txt"), "a") as f:
            f.write(f"{gid}\t{time.strftime('%Y-%m-%d %H:%M:%S', time.gmtime())}\t{why[:160]}\n")
    except OSError:
        pass


def _n_of(gid):
    m = re.search(r"L-meta-(\d+)$", gid or "")
    return int(m.group(1)) if m else 0


def release(lid, reason):
    if reason != "submitted":            # GATEWAY v1: the gate only releases with reason=submitted; others expire
        log("DESK-RELEASE-SKIP", lid, reason, "(GATEWAY v1: submitted only)")
        return
    d = _desk(f"release?lease={lid}&reason={reason}", post=True)
    log("DESK-RELEASE", lid, reason, json.dumps(d)[:120])
    for f in _RELEASE_HOOKS:
        try:
            f(lid, reason)
        except Exception as e:
            log("RELEASE-HOOK-ERROR", repr(e)[:120])
    if isinstance(d, dict) and not d.get("error", "").startswith(("desk paused", "deskguard")) and not _dg.check_answer(d, "release"):
        _DESK_PAUSE[0] = max(_DESK_PAUSE[0], time.time() + 900)      # audit A: non-200 release = shared pause 15 min
        log("DESK-PAUSE", "fail closed on release answer", json.dumps(d)[:160])


PRECLAIM = os.environ.get("WATCH_PRECLAIM", "0") == "1"   # OFF until the PIPELINE 4c pre-check (Lead 13:53)   # Lead 13:50: one claim at detection, parallel to push + PR
_PRE_POOL = ThreadPoolExecutor(4)
SOLO_RE = re.compile(r"PEqualNP\.Represents\.Represents \(fun u v : Fin \d+ => \(\d+ : ℕ\)\.testBit")


def fast_claim(gid, prio=1):
    """Lead 13:50: the claim runs in parallel with commit, push and PR (it never delays the PR). Lease slot and rate
    token (two git refs) are taken at the same time, then the one atomic shared claim ref claim/<gid>, then the desk
    call (audited order, Lead 13:53). Pause guard, budget, rate cap and fail-closed answer check are unchanged.
    Returns (lease id or None, why, slot ref or None)."""
    t0 = time.time()
    if stopped():
        return None, "STOP file on upstream main", None
    if gid in _CLAIMED or gid in _FINAL:
        return None, "already claimed once", None
    if _desk_paused():
        return None, "desk paused", None
    with ThreadPoolExecutor(2) as ex:
        fs = ex.submit(_dg.slot_take, "pc " + gid, float(os.environ.get("WATCH_SLOT_WAIT", "45")))
        fr = ex.submit(lambda: True)     # GATEWAY v1: the request budget lives in deskgate only, no caller rate token
        slot, tok = fs.result(), fr.result()
    if not slot or not tok:
        _dg.slot_free(slot)
        return None, "no lease slot free" if not slot else "rate cap: no claim token within 45 s", None
    if gid in _CLAIMED:
        _dg.slot_free(slot); return None, "already claimed once", None
    _CLAIMED.add(gid)
    if True:         # Lead 13:53: the audited order stays: ONE atomic shared claim ref BEFORE any desk call
        w = []
        if not _dg.acquire(gid, w):
            _dg.slot_free(slot)
            old = _dg.lease_of(gid)
            return (old, "reused the lease recorded on claim/" + gid, None) if old else (None, "deskguard: " + (w[0] if w else "refused"), None)
    t1 = time.time()
    d = _desk(f"next?handle={HANDLE}&gap={gid}&have=proof&another=1")
    t2 = time.time()
    if isinstance(d, dict) and not d.get("error", "").startswith(("desk paused", "deskguard")) and not _dg.check_answer(d, "claim"):
        _DESK_PAUSE[0] = max(_DESK_PAUSE[0], time.time() + 900)
        log("DESK-PAUSE", "fail closed on claim answer", json.dumps(d)[:160])
        _dg.slot_free(slot); return None, "claim answer not understood: desk calls stopped 15 min", None
    if isinstance(d, dict) and d.get("_gone"):
        _FINAL.add(gid); _dg.slot_free(slot); return None, "410: proved first (final)", None
    le = d.get("lease") if isinstance(d, dict) else None
    gp = (d.get("gap") if isinstance(d, dict) else None) or {}
    lid = le.get("id") if isinstance(le, dict) else le
    log("FAST-CLAIM", gid, f"tokens {t1 - t0:.1f}s desk {t2 - t1:.1f}s", json.dumps(_desk_terms(d)) if isinstance(d, dict) else "?",
        "" if lid else json.dumps(d)[:160])
    def _ref(gid=gid, lid=lid, te=(le.get("terms") or {}) if isinstance(le, dict) else None):
        try:                             # the lease id (+ terms) onto the claim ref (reuse by a retry, never a second claim)
            if lid:
                _dg.record_lease(gid, lid, te)
        except Exception:
            pass
    threading.Thread(target=_ref, daemon=True).start()
    if not lid or (isinstance(gp, dict) and gp.get("id") not in (None, gid)):
        _dg.slot_free(slot); return None, "claim refused: " + json.dumps(d)[:200], None
    return str(lid), "claimed", slot


_OWN = {}


def _own_pr(n):
    """True if PR n was opened by us (cached)."""
    if n not in _OWN:
        r = run(["gh", "pr", "view", str(n), "--repo", UP, "--json", "author", "--jq", ".author.login"], timeout=60)
        _OWN[n] = r.stdout.strip() == "Leg0shii" if r.returncode == 0 else True
    return _OWN[n]


def race_ok(gid, kind=None, have=False):
    """Right before a push: still posted+open at the desk, no blocking direct PR. Nobody holds it, or (have)
    we claim it with have=proof: a held step without that claim is never pushed. The lease id is kept
    in _LEASE for the PR body. Value steps (kind 'value', lane atlas) are not desk steps: still posted, no PR."""
    try:
        gj = curl_json_fresh(GAPS, 60)
        if gid in (gj.get("withdrawn") or {}):
            return False, "withdrawn: " + str((gj.get("withdrawn") or {}).get(gid))[:120]
        if kind == "value":
            g = next((x for x in gj["gaps"] if x["id"] == gid), None)
            if g is None:
                return False, "value step no longer posted"
            prs = g.get("pr_numbers") or []
            if isinstance(prs, str):
                prs = json.loads(prs or "[]")
            sys.path.insert(0, os.path.join(TK, "survey"))
            import survey as _sv
            # a rival is a hold only once CI ACCEPTED it (and within the size limit); our own PR always holds
            live = [n for n in prs if _own_pr(n) or (_sv.pr_accepted(n) and not _sv.pr_oversized(n, gid))]
            if live:
                return False, f"PR already open {live}"
            r = run([sys.executable, "-I", os.path.join(TK, "survey", "survey.py"), "check", gid], timeout=120)
            b = json.loads(r.stdout)["blocking_direct_prs"] if r.returncode == 0 else []
            return (not b), (f"blocking PRs {b}" if b else "clear")
        held = {g["id"]: (g.get("holders_now") or (1 if g.get("held_now") else 0)) for g in curl_json_fresh(GAPS, 60)["gaps"]}
        if gid not in held:
            return False, "not on the desk"
        is_h = held[gid] != 0
        if is_h and not (have and HELD_OK) and not _desk_paused():
            return False, "held by someone now"
        if is_h and _desk_paused():         # desk off -> held steps get a PR without a lease
            pass
        if not is_h:                        # GATEWAY v1: no desk/step read; the mirror's offerable_now decides
            g0 = next((x for x in curl_json_fresh(GAPS, 60)["gaps"] if x["id"] == gid), {})
            if g0.get("offerable_now") is False:
                return False, "desk state not offerable (mirror)"
        # the shared 2-h search cache (refreshed <= every 20 s) decides when fresh: blocking = a merged PR, or our
        # own open one (backup rule). Only when it is stale does survey.py run its own GitHub search per step (the
        # per-step search exhausted the account's API limits during the 20:21 UTC wave).
        try:
            _taken_refresh()
        except Exception:
            pass
        if time.time() - _TAKEN["t"] < 60 and _TAKEN.get("steps") is not None:
            b = [e[0] for e in _TAKEN["steps"].get(gid, []) if e[2] or e[1]]
        else:
            r = run([sys.executable, "-I", os.path.join(TK, "survey", "survey.py"), "check", gid], timeout=120)
            if r.returncode:
                return False, "race check failed: " + r.stderr.strip()[:200]
            b = json.loads(r.stdout)["blocking_direct_prs"]
        if b:
            return False, f"blocking PRs {b}"
        if have and HELD_OK and is_h:   # held by someone else: our have=proof lease is required before the push
            if _desk_paused():          # while the desk is off, held steps get a PR, no lease
                return True, "clear, held, desk off: PR without lease"
            lid, why = claim(gid)
            if not lid:
                return False, why
            _LEASE[gid] = lid
            return True, "clear, " + why
        # unheld: the lease is taken in submit() right before gh pr create (Lead D4: every PR carries a lease;
        # claiming here held it through the PR queue, and the desk refuses more than five held at once)
        return True, "clear"
    except Exception as e:  # any doubt = do not push
        return False, f"race check error {e}"


_UP_LOCK = threading.Lock(); _UP_T = [0.0]


def _fetch_upstream(blocking=True):
    """upstream/main is refreshed in the background every 60 s (fetch_upstream_bg, once a round), so a PR never waits
    for a fetch; only the very first submit after start fetches inline. A stale base is harmless: the PR adds one file,
    and survey's race check sees merged PRs."""
    if not blocking and _UP_T[0] == 0:
        return
    with _UP_LOCK:
        if _UP_T[0] == 0 or (not blocking and time.time() - _UP_T[0] > 60):
            _locked_fetch()
            _UP_T[0] = time.time()


FETCH_LOCK = os.environ.get("WATCH_FETCH_LOCK", "/home/pnp/pnp-desk/checkrun/upstream.fetch.lock")
_LOCKREF = re.compile(r"cannot lock ref|unable to update local ref|\.lock': File exists|FAIL: git fetch", re.I)


def _locked_fetch():
    """`git fetch upstream` under the same flock as testrun.sh/formatscan (one fetch of refs/remotes/upstream/main at a
    time machine-wide: parallel fetches failed with "cannot lock ref"); a lock-ref error is retried."""
    import fcntl
    for att in range(3):
        try:
            os.makedirs(os.path.dirname(FETCH_LOCK), exist_ok=True)
            fd = open(FETCH_LOCK, "a")
        except OSError:
            fd = None
        try:
            if fd:
                fcntl.flock(fd, fcntl.LOCK_EX)
            r = run(["git", "-C", REPO, "fetch", "-q", "upstream", "main"], timeout=300)
            if r.returncode == 0:
                try:                       # testrun.sh --quick skips its own fetch for 60 s after this
                    os.utime(os.path.join(os.path.dirname(FETCH_LOCK), "upstream.fetched"))
                except OSError:
                    pass
                return True
        finally:
            if fd:
                fd.close()
        if not _LOCKREF.search(r.stderr or ""):
            return False
        time.sleep(2 + 3 * att)
    return False


def fetch_upstream_bg():
    if _UP_T[0] == 0 or time.time() - _UP_T[0] > 60:
        threading.Thread(target=_fetch_upstream, args=(_UP_T[0] == 0,), daemon=True).start()


_PQ = []; _PQ_LOCK = threading.Lock(); _PUSH_LOCK = threading.Lock()
import heapq, itertools
# PR gate (Lead D1): one `gh pr create` every PR_INTERVAL seconds, a steady stream GitHub's burst limit accepts,
# highest priority first: 0 fresh step (no PR on it yet), 1 fix, 2 backup (rival PRs exist). Transient failures
# (5xx, "Something went wrong", secondary rate limit, timeout) go back into the gate after 30/60/120/240 s.
PR_INTERVAL = float(os.environ.get("WATCH_PR_INTERVAL", "6"))   # Lead 08:27 UTC 27 Nov (ruling 16.16): at most 10 creates a minute for the wave (was 0.25)  # Lead 19:25 UTC: ~8 PR creations in flight; back off only on refusals
_PRG = threading.Condition(); _PRQ = []; _PR_LAST = [0.0]; _PR_SEQ = itertools.count()
_TRANSIENT = re.compile(r"HTTP 5\d\d|Something went wrong|secondary rate limit|submitted too quickly|timed? ?out|"
                        r"connection reset|EOF|502|503|504", re.I)


_PR_SLOW = [1.0]     # adaptive: x2 on "submitted too quickly" (up to x16), decays back 10% per success
# Lead 16:54 UTC 27 Nov (FILE-RATE): GitHub allows 500 content-creating requests an hour per account; hold PR creates
# at WATCH_PR_PER_HOUR (450) in any rolling hour. Seeded from watch.log SUBMIT lines so a re-exec keeps the count.
PR_PER_HOUR = int(os.environ.get("WATCH_PR_PER_HOUR", "450"))
_PR_CAPF = [0.0, None]   # Lead 16:56 UTC: the account-wide sum is held at 450/h; prfilecap.sh writes HOME/pr_per_hour


def _pr_cap():
    """Live hourly cap: HOME/pr_per_hour (written every 10 min by the PC helper: 450 minus the last hour's lease edits
    and closes, never below 200), re-read at most every 30 s; falls back to WATCH_PR_PER_HOUR."""
    if time.time() - _PR_CAPF[0] > 30:
        _PR_CAPF[0] = time.time()
        try:
            v = int(open(os.path.join(HOME, "pr_per_hour")).read().split()[0])
            _PR_CAPF[1] = max(1, v)
        except (OSError, ValueError, IndexError):
            _PR_CAPF[1] = None
    return _PR_CAPF[1] or PR_PER_HOUR
_PR_HOUR = collections.deque([None])     # None = seed from watch.log on first use (HOME is set by then)


def _pr_hour_seed():
    try:
        now = time.time()
        with open(os.path.join(HOME, "watch.log"), "rb") as f:
            f.seek(0, 2); f.seek(max(0, f.tell() - 4_000_000))
            for l in f.read().decode("utf-8", "replace").splitlines():
                if " SUBMIT " in l:
                    try:
                        t = time.mktime(time.strptime(l[:19], "%Y-%m-%d %H:%M:%S"))
                    except ValueError:
                        continue
                    if now - t < 3600:
                        _PR_HOUR.append(t)
    except OSError:
        pass


def _pr_slot(prio):
    me = (prio, next(_PR_SEQ))
    with _PRG:
        heapq.heappush(_PRQ, me)
        while True:
            if _PRQ[0] == me:
                if _PR_HOUR and _PR_HOUR[0] is None:
                    _PR_HOUR.popleft(); _pr_hour_seed()
                while _PR_HOUR and time.time() - _PR_HOUR[0] >= 3600:
                    _PR_HOUR.popleft()
                wait = _PR_LAST[0] + PR_INTERVAL * _PR_SLOW[0] - time.time()
                if len(_PR_HOUR) >= _pr_cap():
                    wait = max(wait, _PR_HOUR[0] + 3600 - time.time())
                if wait <= 0:
                    heapq.heappop(_PRQ); _PR_LAST[0] = time.time(); _PR_HOUR.append(_PR_LAST[0]); _PRG.notify_all()
                    return
                _PRG.wait(timeout=wait)
            else:
                _PRG.wait(timeout=5)


def pr_queue_len():
    with _PRG:
        return len(_PRQ)


_MOVED = re.compile(r"This repository moved\. Please use the new location:\s*(?:remote:)?\s*(https://\S+)")


def _moved(r):
    """GitHub prints "This repository moved" when origin names an old (renamed) fork: point origin at the new URL."""
    m = _MOVED.search(r.stderr or "")
    if m and m.group(1).startswith("https://github.com/Leg0shii/"):     # only ever our own account's repos
        log("FORK-MOVED", m.group(1))
        run(["git", "-C", REPO, "remote", "set-url", "origin", m.group(1)])


def _perr(r):
    """The real push error: drop GitHub's "moved" notice lines, keep the tail (the head was only that notice)."""
    ls = [l for l in (r.stderr or "").splitlines() if l.strip() and "This repository moved" not in l
          and not re.fullmatch(r"remote:\s+https://\S+\s*", l.strip())]
    return " | ".join(ls)[-300:] or (r.stderr or "")[:200]


def _push(c, gid):
    """Group push: parallel submits join one `git push` with many refspecs (one connection, one pack)."""
    ev = {"ref": f"{c}:refs/heads/{gid}", "done": threading.Event(), "err": None}
    with _PQ_LOCK:
        _PQ.append(ev)
    with _PUSH_LOCK:
        if not ev["done"].is_set():
            time.sleep(0.3)                       # let the other submits of this batch join
            with _PQ_LOCK:
                grp = _PQ[:]; _PQ.clear()
            for att in range(4):      # transient GitHub errors (HTTP 408/5xx, timeouts): retry the push itself
                r = run(["git", "-C", REPO, "push", "-q", "-f", "origin"] + [e["ref"] for e in grp], timeout=600)
                _moved(r)
                if r.returncode == 0 or not re.search(r"HTTP (408|429|5\d\d)|timed? ?out|Internal Server Error|"
                                                      r"unexpected disconnect|RPC failed|early EOF", r.stderr, re.I):
                    break
                log("PUSH-RETRY", len(grp), _perr(r)[-160:])
                time.sleep(5 * (att + 1))
            if r.returncode and len(grp) > 1:     # some ref failed: push those one by one so only they can fail
                log("PUSH-GROUP-FAIL", len(grp), _perr(r))
                okref = set(re.findall(r"^ [*+ ] .*-> (\S+)", r.stderr, re.M))
                for e in grp:
                    if e["ref"].split("refs/heads/")[1] in okref:
                        e["done"].set(); continue
                    r1 = run(["git", "-C", REPO, "push", "-q", "-f", "origin", e["ref"]], timeout=300)
                    e["err"] = _perr(r1) if r1.returncode else None; e["done"].set()
            else:
                for e in grp:
                    e["err"] = _perr(r) if r.returncode else None; e["done"].set()
    return ev["err"]


_FORK = {"t": 0.0, "refs": {}, "lock": threading.Lock()}


STAGE_READY = os.environ.get("WATCH_STAGE", "1") != "0"
TEMPLATE_PH = "@@STATEMENT@@"    # TEMPLATE variant: the desk statement is filled in at listing
_TPL_NAME = re.compile(r"\bPEqualNP\.Outside\.NAME\b")


def is_template(txt):
    """worker/templates style (NAME / STATEMENT placeholders) or the @@STATEMENT@@ placeholder."""
    return TEMPLATE_PH in txt or bool(_TPL_NAME.search(txt))


def fill_template(txt, statement, mod):
    """NAME -> module (every occurrence), STATEMENT -> the desk statement verbatim (the LAST occurrence only)."""
    if TEMPLATE_PH in txt:
        txt = txt.replace(TEMPLATE_PH, statement)
    if _TPL_NAME.search(txt):
        txt = re.sub(r"\bNAME\b", mod, txt)
        i = [m.start() for m in re.finditer(r"\bSTATEMENT\b", txt)]
        if i:
            txt = txt[:i[-1]] + statement + txt[i[-1] + len("STATEMENT"):]
    return txt
def _load_staged():
    try:
        d = json.load(open(os.path.join(HOME, "staged.json")))
        return d.get("blob", {}), d.get("stmt", {})
    except Exception:
        return {}, {}


def _save_staged():
    try:
        with open(os.path.join(HOME, "staged.json.tmp"), "w") as f:
            json.dump({"blob": _STAGED, "stmt": _STAGED_STMT}, f)
        os.replace(os.path.join(HOME, "staged.json.tmp"), os.path.join(HOME, "staged.json"))
    except Exception:
        pass


_STAGED, _STAGED_STMT = _load_staged()   # survives self-update re-execs
_STAGED_X = {}      # gid -> blob sha of the file we pushed to fork branch <gid> ahead of listing (STAGED lane)


def stage(gid, path, imports=None, statement=None):
    """STAGED lane (Lead, 23:18 UTC): a pre-solved file for a step that is not listed yet is committed on upstream main
    and pushed to fork branch <gid> NOW, so at listing only `gh pr create` is left (target < 5 s). No desk call, no
    search, no PR here. Re-staging the same file is a no-op."""
    try:
        mod = os.path.basename(path)[:-5]
        rel = f"lean/PEqualNP/Outside/{mod}.lean"
        if is_template(open(path, errors="replace").read()):
            log("STAGE-TEMPLATE", gid, "statement placeholder: filled in and scanned at listing")
            return False
        blob = run(["git", "-C", REPO, "hash-object", "-w", path]).stdout.strip()
        if not blob or _STAGED.get(gid) == blob:
            return False
        # Lead: the format scan runs once, here (the file does not change); a failing file is dropped with an alert
        imps = imports if imports is not None else ["PEqualNP.Defs"]
        env0 = dict(os.environ, PRESTAGE_IMPORTS=json.dumps(imps))
        if mod != gid.replace("-", "_"):
            env0["REL_OVERRIDE"] = rel
        with _FMT_SEM:
            sc = run([FORMATSCAN, path, gid], timeout=600, env=env0)
        if sc.returncode:
            o = (sc.stdout + sc.stderr).strip()
            log("STAGE-SCAN-FAIL", gid, o.splitlines()[-1][:200] if o else "?")
            return False
        _fetch_upstream()
        base = run(["git", "-C", REPO, "rev-parse", "upstream/main"]).stdout.strip()
        if not base or run(["git", "-C", REPO, "cat-file", "-e", f"{base}:{rel}"]).returncode == 0:
            return False
        fd, idx = tempfile.mkstemp(prefix="idx-stage-", dir=os.path.join(HOME, "out")); os.close(fd); os.remove(idx)
        env = dict(os.environ, GIT_INDEX_FILE=idx)
        try:
            run(["git", "-C", REPO, "read-tree", base], env=env)
            run(["git", "-C", REPO, "update-index", "--add", "--cacheinfo", f"100644,{blob},{rel}"], env=env)
            tree = run(["git", "-C", REPO, "write-tree"], env=env).stdout.strip()
        finally:
            if os.path.exists(idx):
                os.remove(idx)
        cenv = dict(os.environ, GIT_AUTHOR_NAME="Leg0shii", GIT_COMMITTER_NAME="Leg0shii",
                    GIT_AUTHOR_EMAIL="46093332+Leg0shii@users.noreply.github.com",
                    GIT_COMMITTER_EMAIL="46093332+Leg0shii@users.noreply.github.com")
        c = run(["git", "-C", REPO, "commit-tree", tree, "-p", base, "-m",
                 gid + "\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>\n"], env=cenv).stdout.strip()
        if not c:
            return False
        err = _push(c, gid)
        if err:
            log("STAGE-FAIL", gid, err[:160]); return False
        _STAGED[gid] = blob
        if statement:
            _STAGED_STMT[gid] = " ".join(statement.split())
        _save_staged()
        with _FORK["lock"]:
            _FORK["refs"][gid] = c
        log("STAGED", gid, c[:8], "(fork branch ready; at listing only the PR is created)")
        return True
    except Exception as e:
        log("STAGE-FAIL", gid, repr(e)[:160]); return False


def _fork_staged(gid, rel, path):
    """True if our fork already has branch <gid> whose <rel> is byte-identical to path (the cloud pre-stages wave
    branches as upstream main + the store file; the STAGED lane does too). Fork refs are listed at most every 15 s."""
    if gid in _STAGED and run(["git", "-C", REPO, "hash-object", path]).stdout.strip() == _STAGED[gid]:
        log("FORK-STAGED", gid, "(staged by us, PR only)")
        return True
    with _FORK["lock"]:
        if time.time() - _FORK["t"] > 15:
            r = run(["git", "-C", REPO, "ls-remote", "origin", "refs/heads/L-meta-*"], timeout=60)
            if r.returncode == 0:
                _FORK["refs"] = {l.split()[1].split("refs/heads/")[1]: l.split()[0] for l in r.stdout.splitlines() if l.strip()}
                _FORK["t"] = time.time()
        sha = _FORK["refs"].get(gid)
    if not sha:
        return False
    if run(["git", "-C", REPO, "cat-file", "-e", sha]).returncode != 0:
        run(["git", "-C", REPO, "fetch", "-q", "origin", gid], timeout=120)
    blob = run(["git", "-C", REPO, "rev-parse", f"{sha}:{rel}"]).stdout.strip()
    mine = run(["git", "-C", REPO, "hash-object", path]).stdout.strip()
    if blob and blob == mine:
        log("FORK-STAGED", gid, sha[:8], "(no push, PR only)")
        return True
    return False


_FH = {"t": 0.0, "v": (True, "not read yet")}


def filing_halted():
    """Lead 05:42 UTC 27 Nov (red team V14): the PC opens no PR while the newest toolkit filing/stop/<epoch> is newer
    than the newest filing/go/<epoch>, same rule as the cloud opener (fork submit.py filing_halted). The refs are read
    through the toolkit clone's authenticated origin, 3 tries 2 s apart; unreadable = halted (fail closed). Cached
    10 s. FILING_FIXTURE = ls-remote text (selftest)."""
    if os.environ.get("FILING_FIXTURE") is not None:
        txt, rc = os.environ["FILING_FIXTURE"], (1 if os.environ.get("FILING_FIXTURE_RC") == "1" else 0)
    else:
        if time.time() - _FH["t"] < 10:
            return _FH["v"]
        txt, rc = "", 1
        for k in range(3):
            try:
                r = run(["git", "-C", TK, "ls-remote", "origin", "refs/heads/filing/*"], timeout=30)
                txt, rc = r.stdout, r.returncode
            except Exception:
                txt, rc = "", 1
            if rc == 0:
                break
            time.sleep(2)
    if rc:
        v = (True, "filing refs unreadable (fail closed)")
    else:
        ep = lambda k: max([int(x) for x in re.findall(r"/filing/%s/(\d+)$" % k, txt, re.M)] or [0])
        st, go = ep("stop"), ep("go")
        v = (True, f"filing halted: filing/stop/{st} newer than filing/go/{go or '-'}") if st > go else (False, "")
    if os.environ.get("FILING_FIXTURE") is None:
        _FH.update(t=time.time(), v=v)
    return v


_LI_RE = re.compile(r"https://www\.linkedin\.com/in/[A-Za-z0-9%_.\-]+/?")


def linkedin_par():
    """As upstream tools/pnp.sh line 896: the paragraph "**LinkedIn profile**: <url>"
    for every new PR body, read from ~/.config/pnp/linkedin (chmod 600, never logged). Missing or malformed: no line."""
    try:
        v = open(os.path.expanduser(os.environ.get("WATCH_LINKEDIN_FILE", "~/.config/pnp/linkedin"))).read().strip()
    except OSError:
        return ""
    return f"\n\n**LinkedIn profile**: {v}" if _LI_RE.fullmatch(v) else ""


def pr_body(desc, lease=None):
    """description, LinkedIn paragraph, Lease paragraph, footer (same order as the cloud opener)"""
    return (ATTRIB + desc + linkedin_par() + (f"\n\nLease: {lease}" if lease else "") +
            "\n\n🤖 Generated with [Claude Code](https://claude.com/claude-code)" + (f"\n\n{SESSION}" if SESSION else ""))


def add_lease(body, lid):
    """the Lease paragraph after the description and LinkedIn paragraph, before the footer"""
    k = body.find("\n\n🤖 Generated")
    return (body[:k] + f"\n\nLease: {lid}" + body[k:]) if k >= 0 else body + f"\n\nLease: {lid}"


_SIGHT_FAM = {}                    # gid -> family name of the file being submitted (handle_file)
_SIGHT_USED = {"mtime": None, "n": 0}
_SIGHT_POOL = ThreadPoolExecutor(4)
SIGHT_WAIT = 20.0


def sight_on(gid):
    """Lead SIGHT-FIRST 17:27 UTC 27 Nov (lease at sight for census units):
    claim through the gate BEFORE the PR for the families in HOME/lf_sight, read live. File format: one line
    "<fam>[,<fam>...] <units>" (units 0 = unlimited, N = at most N sight claims per version of the file). No file,
    empty or unreadable = OFF (the watcher behaves exactly as before)."""
    f = os.path.join(HOME, "lf_sight")
    try:
        st = os.stat(f); parts = open(f).read().split()
        fams, units = set(parts[0].split(",")), int(parts[1]) if len(parts) > 1 else 1
    except (OSError, ValueError, IndexError):
        return False
    if _SIGHT_FAM.get(gid) not in fams:
        return False
    if _SIGHT_USED["mtime"] != st.st_mtime:
        _SIGHT_USED.update(mtime=st.st_mtime, n=0)
    if units > 0 and _SIGHT_USED["n"] >= units:
        return False
    _SIGHT_USED["n"] += 1
    return True


def sight_claim(gid):
    """One claim through the gate, at most SIGHT_WAIT s. Returns (lease or None, answer, future). On a timeout the
    future is returned: a lease that arrives later goes into the (unleased) PR's body by edit after the PR is open,
    then it is released as submitted (late-lease path); with no PR it is released ("other")."""
    fut = _SIGHT_POOL.submit(claim, gid, 2, SIGHT_WAIT)
    try:
        lid, why = fut.result(timeout=SIGHT_WAIT)
        return lid, why, None
    except Exception as e:
        return None, "no answer in %.0f s (%s)" % (SIGHT_WAIT, type(e).__name__), fut


def sight_late(gid, fut, url, body):
    def _run():
        try:
            lid, why = fut.result(timeout=300)
        except Exception as e:
            log("SIGHT-LATE", gid, "no answer at all:", repr(e)[:80]); return
        if not lid:
            log("SIGHT-LATE", gid, "refused late:", why[:120]); return
        _HELD_NOW.add(lid)
        try:
            if url:
                e = run(["gh", "pr", "edit", url, "--body", add_lease(body, lid)], timeout=60)
                log("SIGHT-LATE-LEASE", gid, lid, "Lease line added" if e.returncode == 0 else "body edit failed: " + e.stderr.strip()[:120])
                release(lid, "submitted")
            else:
                log("SIGHT-LATE-RELEASE", gid, lid, "no PR"); release(lid, "other")
        finally:
            _HELD_NOW.discard(lid)
    threading.Thread(target=_run, daemon=True).start()


def submit(gid, path, desc, lease=None, prio=0, kind=None):
    """Commit built with git plumbing on a private index (no worktree, no checkout): safe to run in parallel."""
    if stopped():
        return None, "STOP file on upstream main"
    h, why = filing_halted()           # Lead 05:42 (V14): one rejection halts the PC's own PRs too
    if h:
        log("FILING-HALT", gid, why)
        return None, why
    if held_by_other(gid, lease):
        log("HELD-SKIP", gid, f"held by {_HOLDERS.get(gid)} other agent(s) at the desk, no lease of ours: no new PR (Lead 14:22)")
        return None, "held by another agent: no new PR"
    pre = None
    if (PRECLAIM and LEASES_ON and not lease and kind not in ("value", "early") and gid not in _EARLY_DONE
            and _HELD.get(gid, 0) == 0 and gid not in _CLAIMED and not _desk_paused()):
        pre = _PRE_POOL.submit(fast_claim, gid, rate_prio(gid, prio == 2))
    mod = os.path.basename(path)[:-5]          # L_meta_N, or V_meta_N__kK for a value step
    rel = f"lean/PEqualNP/Outside/{mod}.lean"
    _fetch_upstream()
    base = run(["git", "-C", REPO, "rev-parse", "upstream/main"]).stdout.strip()
    if not base:
        return None, "no upstream/main"
    if run(["git", "-C", REPO, "cat-file", "-e", f"{base}:{rel}"]).returncode == 0:
        return None, "file already in upstream main"
    fd, idx = tempfile.mkstemp(prefix="idx-", dir=os.path.join(HOME, "out")); os.close(fd); os.remove(idx)
    env = dict(os.environ, GIT_INDEX_FILE=idx)
    try:
        blob = run(["git", "-C", REPO, "hash-object", "-w", path]).stdout.strip()
        if run(["git", "-C", REPO, "read-tree", base], env=env).returncode:
            return None, "read-tree failed"
        run(["git", "-C", REPO, "update-index", "--add", "--cacheinfo", f"100644,{blob},{rel}"], env=env)
        tree = run(["git", "-C", REPO, "write-tree"], env=env).stdout.strip()
        changed = run(["git", "-C", REPO, "diff-tree", "--name-only", "-r", base, tree]).stdout.split()
        if changed != [rel]:
            return None, f"unexpected changed files {changed}"
        msg = gid + "\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>\n" + (f"Claude-Session: {SESSION}\n" if SESSION else "")
        cenv = dict(os.environ, GIT_AUTHOR_NAME="Leg0shii", GIT_COMMITTER_NAME="Leg0shii",
                    GIT_AUTHOR_EMAIL="46093332+Leg0shii@users.noreply.github.com",
                    GIT_COMMITTER_EMAIL="46093332+Leg0shii@users.noreply.github.com")
        c = run(["git", "-C", REPO, "commit-tree", tree, "-p", base, "-m", msg], env=cenv).stdout.strip()
        if not c:
            return None, "commit-tree failed"
        staged = _fork_staged(gid, rel, path)
        err = None if staged else _push(c, gid)     # cloud pre-staged fork branch with this exact file: just open the PR
        if err:
            return None, "push: " + err
        own = None                       # a lease claimed here is released here (submitted / other)
        late = False
        lf_done = False                  # the lease-first claim runs once per submit, not once per PR attempt
        sight_fut = None                 # SIGHT-FIRST: a claim still running after 20 s (late lease -> body edit)
        for att in range(5):
            _pr_slot(prio)
            if stopped():                # STOP may appear while this PR waited in the queue
                if own:
                    release(own, "other")
                return None, "STOP file on upstream main"
            # a lease on an UNHELD step costs two desk calls (3 s apart, rate limited): only when no other PR waits
            # Lead 4b: no desk call for unheld steps. PREPARED (off): WATCH_LEASES=1 = "leases on: cloud and PC" -
            # claim every step before its PR through deskguard (one claim per step, no retries), Lease line in the body,
            # release once submitted, at most LEASE_MAX held at once; any pause answer stops desk calls (guard + local).
            if gid in _ASKED and not lease:
                lease = own = _ASKED[gid]; _HELD_NOW.add(own)     # desk/next handed us this step: its lease in the body
                log("ASK-LEASE-IN-BODY", gid, own)
            elif kind == "early" or gid in _EARLY_DONE:
                pass                     # EARLY lane: not listed when filed, no desk call (late lease: Lead probes first)
            elif not lease and not own and not lf_done and kind != "value" and sight_on(gid):
                lf_done = True           # SIGHT-FIRST: claim, PR with the Lease line, release after the PR; any other answer -> PR unleased now
                t_s = time.time()
                lid, cwhy, sight_fut = sight_claim(gid)
                if lid:
                    lease = own = lid; _HELD_NOW.add(lid)
                    log("SIGHT-LEASE", gid, lid, "%.1fs" % (time.time() - t_s), cwhy[:60])
                else:
                    log("SIGHT-UNLEASED", gid, "%.1fs" % (time.time() - t_s), "answer:", cwhy[:140])
                    _unleased(gid, "sight: " + cwhy)
            elif LEASES_ON and not lease and kind != "value" and _HELD.get(gid, 0) > 0 and not _dg.lease_of(gid):
                log("DESK-HELD", gid, "handed to another agent (head start): " + ("no PR (lease-first)" if LEASE_FIRST else "PR without a lease, no desk call"))
                if LEASE_FIRST:
                    return None, "held by another agent: no PR (lease-first)"
            elif pre is not None:        # Lead 13:50: the parallel claim; the PR never waits for it
                if pre.done() and not own:
                    lid, cwhy, slot = pre.result()
                    if lid:
                        lease = own = lid; _HELD_NOW.add(lid); _SLOT_OF[lid] = slot
                        log("FAST-CLAIM-IN-BODY", gid, lid)
            elif LEASE_FIRST and LEASES_ON and not lease and kind not in ("value", "early") and not own and not lf_done:
                # lease rule (upstream tools/pnp.sh submit): one claim through deskguard
                # BEFORE the PR (prio 2; token and slot wait up to LF_WAIT = 3 min). Granted: PR with the Lease line.
                # Held by another agent, a pause/warning answer, STOP or proved first: NO PR (unleased.txt).
                # Any other refusal (cap, not open, reserved, unreachable, no token/slot in 3 min): PR WITHOUT a lease
                # at once, if no rival PR is on the step.
                lf_done = True
                t_lf = time.time()
                slot = _dg.slot_take("pc " + gid, wait=LF_WAIT)
                lid, cwhy = claim(gid, prio=2, wait=max(5.0, LF_WAIT - (time.time() - t_lf))) if slot \
                    else (None, f"no lease slot free in {LF_WAIT:.0f} s (4 team-wide)")
                if lid:
                    lease = own = lid; _HELD_NOW.add(lid); _SLOT_OF[lid] = slot
                    log("LEASE-FIRST", gid, lid, cwhy[:80])
                else:
                    _dg.slot_free(slot)
                    case = lf_case(cwhy)
                    if case == "bare" and rival_pr(gid):
                        case = "rival"
                    elif case == "bare" and mirror_held(gid):
                        case = "held"            # GATEWAY 4: the mirror shows a holder -> skip, no PR
                    if case != "bare":
                        log("LEASE-FIRST-NO-PR", gid, case, cwhy[:160])
                        _unleased(gid, case + ": " + cwhy)
                        return None, f"lease-first: {case}, no PR (" + cwhy[:80] + ")"
                    log("LEASE-FIRST-BARE-PR", gid, "claim refused, no rival PR: PR without a lease (" + cwhy[:120] + ")")
                    _unleased(gid, "bare PR: " + cwhy)
            elif LATE_LEASE and LEASES_ON and not lease and kind != "value":
                late = True              # Lead 13:37: PR FIRST; the claim runs after the PR is open (below)
            elif LEASES_ON and not lease and kind != "value" and not _desk_paused():
                # audit B/C: team-wide lease slots (deskguard, shared with the cloud opener), wait up to 45 s, else no lease
                slot = _dg.slot_take("pc " + gid, wait=float(os.environ.get("WATCH_SLOT_WAIT", "45")))
                lid, cwhy = claim(gid, prio=rate_prio(gid, prio == 2)) if slot else (None, "no lease slot free (4 team-wide)")
                if lid:
                    lease = own = lid; _HELD_NOW.add(lid); _SLOT_OF[lid] = slot
                else:
                    _dg.slot_free(slot)
                    log("DESK-CLAIM-FAIL", gid, cwhy[:160])
                    if prio != -1 and re.search(r"no lease slot|budget", cwhy):
                        # Lead 08:34: over budget or no slot -> the cloud opener takes it (ready/), never a PR without a lease
                        if push_ready(gid, path):
                            return None, "handed to the cloud opener (" + cwhy[:60] + ")"
            body = pr_body(desc, lease)
            try:
                r = run(["gh", "pr", "create", "--repo", UP, "--head", f"Leg0shii:{gid}", "--base", "main", "--title", gid, "--body", body], timeout=120)
            except subprocess.TimeoutExpired:
                r = types.SimpleNamespace(returncode=1, stdout="", stderr="timeout")
            if re.search(r"https://\S+", r.stdout) or "already exists" in r.stderr:
                _PR_SLOW[0] = max(1.0, _PR_SLOW[0] * 0.9)
                break                    # (an existing PR for our branch is a success: its URL is in stderr)
            if not _TRANSIENT.search(r.stderr + r.stdout) or att == 4:
                break
            if re.search(r"too quickly|secondary rate", r.stderr, re.I):
                _PR_SLOW[0] = min(16.0, _PR_SLOW[0] * 2)
            log("PR-RETRY", gid, f"in {30 * 2 ** att}s:", r.stderr.strip()[:120], f"(gate x{_PR_SLOW[0]:.1f})")
            time.sleep(30 * 2 ** att)
        url = (re.findall(r"https://github\.com/\S+/pull/\d+", r.stdout + r.stderr) or [None])[0]
        if sight_fut is not None and not own:
            sight_late(gid, sight_fut, url, body)
        if pre is not None and not own:
            def _pre_late(gid=gid, url=url, body=body, pre=pre):
                lid, cwhy, slot = pre.result()
                if not lid:
                    return
                try:
                    _HELD_NOW.add(lid)
                    if url:
                        e = run(["gh", "pr", "edit", url, "--body", add_lease(body, lid)], timeout=60)
                        log("LATE-LEASE", gid, lid, "Lease line added" if e.returncode == 0 else "body edit failed: " + e.stderr.strip()[:120])
                        release(lid, "submitted")
                    else:
                        log("DESK-KEEP", lid, "PR not opened: lease kept for the retry")
                finally:
                    _HELD_NOW.discard(lid); _dg.slot_free(slot)
            threading.Thread(target=_pre_late, daemon=True).start()
        if late and url and not _desk_paused():
            # late lease (Lead 13:37 probe): one claim through deskguard after the PR is open, off the critical path;
            # a granted lease goes into the PR body by edit, then it is released like any submitted PR's lease
            def _late(gid=gid, url=url, body=body, prio=prio):
                if _HELD.get(gid, 0) > 0:     # Lead 13:52: desk call only while the step shows unheld right now
                    log("LATE-LEASE", gid, "held by now (desk/status): no desk call, PR stays without a lease"); return
                slot = _dg.slot_take("pc " + gid, wait=float(os.environ.get("WATCH_SLOT_WAIT", "45")))
                if not slot:
                    log("LATE-LEASE", gid, "no lease slot free: PR stays without a lease"); return
                try:
                    if _HELD.get(gid, 0) > 0:
                        log("LATE-LEASE", gid, "held by now (desk/status): no desk call, PR stays without a lease"); return
                    lid, cwhy = claim(gid, prio=rate_prio(gid, prio == 2))
                    if not lid:
                        log("LATE-LEASE", gid, "refused:", cwhy[:160]); return
                    _HELD_NOW.add(lid)
                    e = run(["gh", "pr", "edit", url, "--body", add_lease(body, lid)], timeout=60)
                    log("LATE-LEASE", gid, lid, "Lease line added" if e.returncode == 0 else "body edit failed: " + e.stderr.strip()[:120])
                    release(lid, "submitted")
                    _HELD_NOW.discard(lid)
                finally:
                    _dg.slot_free(slot)
            threading.Thread(target=_late, daemon=True).start()
        if own:     # release off the critical path
            def _rel(own=own, ok=bool(url)):
                try:
                    if ok:
                        release(own, "submitted")
                    else:      # audit D: failed PR create keeps the lease (on claim/<id>) for the retry; expires 45 min
                        log("DESK-KEEP", own, "PR not opened: lease kept for the retry")
                finally:
                    _HELD_NOW.discard(own); _dg.slot_free(_SLOT_OF.pop(own, None))
            threading.Thread(target=_rel, daemon=True).start()
        return url, (r.stderr[:200] if not url else "ok")
    finally:
        if os.path.exists(idx):
            os.remove(idx)


def handle(g, fam, args, state, batch=None):
    gid = g["id"]
    out = os.path.join(HOME, "out", gid.replace("-", "_") + ".lean")
    t0 = time.time()
    try:
        ok = fam.generate(g, out)
    except Exception:
        log("GENFAIL", gid, fam.NAME, traceback.format_exc().splitlines()[-1][:200])
        return "genfail"
    if not ok:
        log("NOGEN", gid, fam.NAME)
        return "nogen"
    if isinstance(ok, str):      # a family may name its own file (value steps: V_meta_N__kK.lean)
        out = ok
    log("GEN", gid, fam.NAME, f"{time.time() - t0:.1f}s", os.path.getsize(out), "bytes")
    if batch is not None:
        batch.append((g, fam, out, t0)); return "batched"
    return handle_file(g, fam, args, state, out, t0)


# cloud backup (fork workflow backup.yml) runs this same file: its own guard script, its own status branches
FORMATSCAN = os.environ.get("WATCH_FORMATSCAN") or os.path.join(TK, "formatscan.sh")
BACKUP = os.environ.get("WATCH_BACKUP", "0") == "1"
STATUS_REF = os.environ.get("WATCH_STATUS_REF", "status/backup-alerts" if BACKUP else "status/alerts")
HEARTBEAT_REF = "status/backup-heartbeat" if BACKUP else "status/heartbeat"
SUBMIT_PAR = int(os.environ.get("WATCH_SUBMIT_PAR", "64"))    # files in flight (they wait in the PR gate, by priority)
_FMT_SEM = threading.Semaphore(int(os.environ.get("WATCH_FMT_PAR", "4")))   # formatscan runs at once (CPU)


class Batch:
    """Bulk submit, streamed: each finished file (cache hit, background result, ready/ branch) starts its format
    check, race check and PR at once, up to SUBMIT_PAR in parallel; results() waits for all of them."""

    def __init__(self, args, state):
        self.args, self.state, self.t = args, state, time.time()
        self.ex = ThreadPoolExecutor(max_workers=max(1, SUBMIT_PAR)); self.futs = {}; self.after = {}

    def append(self, item, after=None):
        g, fam, out, t0 = item
        self.futs[g["id"]] = self.ex.submit(handle_file, g, fam, self.args, self.state, out, t0)
        if after:
            self.after[g["id"]] = after

    def results(self):
        res = {}
        for gid, f in self.futs.items():
            try:
                res[gid] = f.result()
            except Exception as e:
                log("SUBMIT-ERROR", gid, repr(e)[:200]); res[gid] = "submitfail"
            if gid in self.after:
                try:
                    self.after[gid](res[gid])
                except Exception as e:
                    log("BATCH-AFTER-ERROR", gid, repr(e)[:200])
        self.ex.shutdown(wait=True)
        if res:
            log("BATCH", len(res), "files", f"{time.time() - self.t:.0f}s",
                json.dumps({k: list(res.values()).count(k) for k in set(res.values())}))
        self.futs, self.after = {}, {}
        return res


def flush_batch(batch, args, state):
    return batch.results()


# T9b family gate (Lead 05:52 UTC 27 Nov, ENFORCE NOW): the PC files only families whose newest compile sample on
# toolkit ref status/family-compile (lines "utc family sample ok|tight|fail|FAIL|NOSAMPLE seconds [pinned2]"; a pinned2
# line beats an unpinned one) is ok or tight. Unknown or failing = no PR. Exception (Lead, measured: 6/6 merged on
# 26 Nov): the ready/ lane (worker files, tl6c table) counts as ok until its own pinned sample lands. Unreadable ref =
# the last good table, never "all allowed".
_FG = {"t": 0.0, "tab": None}
FAMILY_GATE = os.environ.get("WATCH_FAMILY_GATE", "1") == "1"


def family_table():
    if time.time() - _FG["t"] < 60 and _FG["tab"] is not None:
        return _FG["tab"]
    _FG["t"] = time.time()
    if run(["git", "-C", TK, "fetch", "-q", "origin", "refs/heads/status/family-compile"], timeout=60).returncode == 0:
        txt = run(["git", "-C", TK, "show", "FETCH_HEAD:family-compile.txt"]).stdout
        tab = {}
        for l in txt.splitlines():
            p = l.split()
            if len(p) >= 5:
                pinned = "pinned2" in p[5:6]
                cur = tab.get(p[1])
                if cur is None or pinned or not cur[1]:
                    tab[p[1]] = (p[3], pinned)
        _FG["tab"] = tab
    return _FG["tab"] or {}


def family_allowed(name):
    if not FAMILY_GATE:
        return True, "gate off"
    r = family_table().get(name)
    if r is None:
        return (True, "ready/ exception until its pinned sample") if name == "ready" else (False, "no compile sample yet")
    if not r[1]:                       # only the 2-core pinned standard counts (Lead 05:51); unpinned = unknown
        return (True, "ready/ exception until its pinned sample") if name == "ready" else (False, "only an unpinned sample")
    return (r[0] in ("ok", "tight")), f"pinned sample {r[0]}"


NGL_BIG = int(os.environ.get("WATCH_NGL_BIG", "320000"))   # Lean files over 320,000 bytes are held, every generated family (Lead 07:40 UTC 28 Nov: all 45 checker timeouts >= 323,625 B)


def handle_file(g, fam, args, state, out, t0=None):
    gid = g["id"]
    _SIGHT_FAM[gid] = getattr(fam, "NAME", "?")
    ok_f, why_f = family_allowed(getattr(fam, "NAME", "?"))
    if getattr(fam, "NAME", "?") in families_off():
        ok_f, why_f = False, "family switched off (families_off)"
    if not ok_f:
        log("FAMILY-GATE", gid, getattr(fam, "NAME", "?"), why_f, "-> not filed (Lead 05:52 T9b)")
        return "family-gate"
    if True:                                     # Lead 07:40/07:41 UTC 28 Nov: EVERY family incl. ready/ files the watcher files (HOLD-BIG, kept)
        try:
            sz = os.path.getsize(out)
        except OSError:
            sz = 0
        if sz > NGL_BIG:
            log("HOLD-BIG", gid, getattr(fam, "NAME", "?"), f"{sz} bytes > {NGL_BIG}: not filed (hold list, file kept)")
            try:
                with open(os.path.join(HOME, "hold_big.txt"), "a") as f:
                    f.write(f"{time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())}\t{gid}\t{sz}\t{out}\n")
            except OSError:
                pass
            return "held-big"
    t0 = t0 or time.time()
    fmod = os.path.basename(out)[:-5]
    env = dict(os.environ)
    if fmod != gid.replace("-", "_"):             # value steps: V_meta_N__kK.lean
        env["REL_OVERRIDE"] = f"lean/PEqualNP/Outside/{fmod}.lean"
    full = not getattr(fam, "TRUSTED", False) or args.full_check
    if not args.dry_run and stopped():    # STOP: keep the file, retry once STOP is gone (not a lost race)
        log("SUBMIT-FAIL", gid, "STOP file on upstream main")
        return "submitfail"
    race = {}
    if not full and not args.dry_run:      # race check (and desk claim) runs while formatscan runs: saves seconds
        rt = threading.Thread(target=lambda: race.update(r=race_ok(gid, g.get("kind"), have=True)))
        rt.start()
    staged_ok = (gid in _STAGED and run(["git", "-C", REPO, "hash-object", out]).stdout.strip() == _STAGED[gid]
                 and (gid not in _STAGED_STMT or _STAGED_STMT[gid] == " ".join((g.get("statement") or "").split())))
    for att in range(3):
        if staged_ok:          # scanned when it was staged and unchanged since: fire the PR right away
            r = types.SimpleNamespace(returncode=0, stdout="staged", stderr=""); break
        with _FMT_SEM:
            r = run([FORMATSCAN, out, gid], timeout=600, env=env)
        if not (r.returncode and _LOCKREF.search(r.stdout + r.stderr)):
            break
        log("FORMAT-RETRY", gid, "upstream fetch lock busy")   # a concurrent fetch, not a fault of the file
        time.sleep(3 + 3 * att)
    if r.returncode and _LOCKREF.search(r.stdout + r.stderr):
        log("SUBMIT-FAIL", gid, "formatscan: upstream fetch lock busy (retried later)")
        if not full and not args.dry_run:
            rt.join()
            lid = _LEASE.pop(gid, None)
            if lid:
                release(lid, "other")
        return "submitfail"
    if r.returncode:
        log("FORMAT-FAIL", gid, (r.stdout + r.stderr).strip().splitlines()[-1][:200])
        if not full and not args.dry_run:
            rt.join()
            lid = _LEASE.pop(gid, None)
            if lid:
                release(lid, "other")
        return "formatfail"
    if full:
        r = run([os.path.join(TK, "testrun.sh"), out, gid], timeout=3000)
        if r.returncode:
            log("CHECK-FAIL", gid, (r.stdout + r.stderr).strip().splitlines()[-1][:200])
            return "checkfail"
        log("CHECK-OK", gid)
    if args.dry_run:
        log("DRY", gid, "ready at", out)
        return "dry"
    if not full:
        rt.join(); ok, why = race["r"]
    else:
        ok, why = race_ok(gid, g.get("kind"), have=(fam is not Ready))   # ready/ files never call the desk (cloud's)
    if not ok:
        if why.startswith(("race check failed", "race check error")):
            log("SUBMIT-FAIL", gid, why[:160], "(race check error: retried)")
            return "submitfail"
        log("RACE-LOST", gid, why)
        return "race"
    lid = _LEASE.pop(gid, None)
    if why != "clear":
        log("RACE-OK", gid, why)
    if in_wave(gid):
        _TAKEN["t"] = 0 if time.time() - _TAKEN["t"] > 20 else _TAKEN["t"]
        if rival_recent(gid) or gid in taken_txt():
            log("RACE-LOST", gid, "wave: a rival already filed (fresh search / taken.txt), skipped for a free step")
            return "race"
    url, why = submit(gid, out, getattr(fam, "DESC", "Generated proof."), lease=lid, prio=(-1 if fam is Ready else (2 if _pr_open(g) else 0)), kind=g.get("kind"))
    if url and fam is not Ready and getattr(fam, "NAME", "") != "astore":
        try:
            import store                      # a reposted statement is then a lookup
            store.put_file(g, out, fam.NAME)
        except Exception:
            pass
    if lid and url:
        release(lid, "submitted")      # audit D: a failed PR keeps its lease (recorded on claim/<id>) for the retry
    if not url and why.startswith("handed to the cloud opener"):
        log("HANDOFF", gid, why)
        return "handed"                # terminal here: the cloud opener owns the step now
    kind = "backup" if _pr_open(g) else "first"    # report: first in line vs backup (a rival PR existed)
    log("SUBMIT" if url else "SUBMIT-FAIL", gid, url or why, f"{time.time() - t0:.0f}s after match,",
        f"{time.time() - state['seen'][gid]:.0f}s after first seen", f"[{kind}]")
    if not url and why == "file already in upstream main":
        return "race"                       # merged meanwhile: drop (a ready/ branch is deleted), no retries
    return "submitted" if url else "submitfail"


class Ready:
    """Proof files AI workers pushed to pnp-toolkit branches ready/<ID> after the official checker ACCEPTED them."""
    NAME = "ready"; TRUSTED = True; DESC = "Proof written by an AI worker."


READY_GRACE = float(os.environ.get("WATCH_READY_GRACE", "600"))   # Lead 05:42: 600 s until the drain-state check (was 30)  # 8x8 wave (14:10 UTC 26 Nov, cloud runner queue ~4 min): the PC takes ready/ after 30 s (was 90)


def _cloud_pr(gid):
    """URL of our open PR from fork branch <gid> (the cloud-pr workflow or an earlier round opened it), else None."""
    r = run(["gh", "api", f"repos/{UP}/pulls?head=Leg0shii:{gid}&state=open", "--jq", ".[].html_url"], timeout=60)
    return (r.stdout.split() or [None])[0] if r.returncode == 0 else None


FORK_MIRROR = os.environ.get("WATCH_FORK_MIRROR", "1") == "1"
_FM = {"t": 0.0, "sha": ""}


def mirror_to_fork(out, state):
    """Copy each new pnp-toolkit ready/<ID> to the fork as ready/<ID> (fork main + ready/<file>): the fork's Actions
    workflow cloud-pr.yml then opens the PR in parallel with us (same branch name and own-PR check: no duplicates).
    Workers' ready.sh does this too, but old checkouts do not. Skips branches already on the fork; 3 refs per push
    (GitHub starts no workflow for pushes of more than 3 refs). WATCH_FORK_MIRROR=0 turns it off."""
    if not FORK_MIRROR:
        return
    mir = state.setdefault("mirrored", {})
    new = []
    for line in out.splitlines():
        sha, ref = line.split()
        gid = ref.split("refs/heads/ready/")[1]
        if f"{gid}:{sha}" not in mir:
            new.append((gid, sha))
    if not new:
        return
    if time.time() - _FM["t"] > 120 or not _FM["sha"]:
        run(["git", "-C", REPO, "fetch", "-q", "origin", "+main:refs/remotes/origin/main"], timeout=120)
        _FM["sha"] = run(["git", "-C", REPO, "rev-parse", "refs/remotes/origin/main"]).stdout.strip(); _FM["t"] = time.time()
    on_fork = set(run(["git", "-C", REPO, "ls-remote", "origin", "refs/heads/ready/*"], timeout=60).stdout.split())
    refs = []
    env = dict(os.environ, GIT_AUTHOR_NAME="Leg0shii", GIT_COMMITTER_NAME="Leg0shii",
               GIT_AUTHOR_EMAIL="46093332+Leg0shii@users.noreply.github.com", GIT_COMMITTER_EMAIL="46093332+Leg0shii@users.noreply.github.com")
    todo = [(gid, sha) for gid, sha in new if f"refs/heads/ready/{gid}" not in on_fork]
    for gid, sha in new:
        mir[f"{gid}:{sha}"] = time.time()
    if not todo or not _FM["sha"]:
        return
    run(["git", "-C", TK, "fetch", "-q", "origin"] + [sha for _, sha in todo], timeout=300)   # one fetch for all
    for gid, sha in todo:
        names = [x for x in run(["git", "-C", TK, "ls-tree", "--name-only", sha, "ready/"]).stdout.split() if x.endswith(".lean")]
        if len(names) != 1:
            continue
        body = run(["git", "-C", TK, "show", f"{sha}:{names[0]}"]).stdout
        blob = subprocess.run(["git", "-C", REPO, "hash-object", "-w", "--stdin"], input=body, capture_output=True, text=True).stdout.strip()
        fd, idx = tempfile.mkstemp(prefix="midx-", dir=os.path.join(HOME, "out")); os.close(fd); os.remove(idx)
        ienv = dict(os.environ, GIT_INDEX_FILE=idx)
        try:
            run(["git", "-C", REPO, "read-tree", _FM["sha"]], env=ienv)
            run(["git", "-C", REPO, "update-index", "--add", "--cacheinfo", f"100644,{blob},{names[0]}"], env=ienv)
            tree = run(["git", "-C", REPO, "write-tree"], env=ienv).stdout.strip()
        finally:
            if os.path.exists(idx):
                os.remove(idx)
        c = run(["git", "-C", REPO, "commit-tree", tree, "-p", _FM["sha"], "-m", f"ready {gid} (watcher mirror)"], env=env).stdout.strip()
        if c:
            refs.append(f"{c}:refs/heads/ready/{gid}")
    for i in range(0, len(refs), 3):
        r = run(["git", "-C", REPO, "push", "-q", "-f", "origin"] + refs[i:i + 3], timeout=120)
        log("FORK-MIRROR" if r.returncode == 0 else "FORK-MIRROR-FAIL", " ".join(x.split("/")[-1] for x in refs[i:i + 3]),
            "" if r.returncode == 0 else r.stderr.strip()[:120])
    for k in [k for k, t in mir.items() if time.time() - t > 86400]:
        mir.pop(k, None)


def intake_ready(args, state, gaps_by_id, held, batch=None):
    out = run(["git", "-C", TK, "ls-remote", "origin", "refs/heads/ready/*"], timeout=120).stdout
    try:
        mirror_to_fork(out, state)
    except Exception as e:
        log("FORK-MIRROR-ERROR", repr(e)[:200])
    jobs = []
    for line in out.splitlines():
        sha, ref = line.split()
        gid = ref.split("refs/heads/ready/")[1]
        key = f"ready:{gid}:{sha}"
        if key in state["done"]:     # a failed PR creation (or a round cut off mid-batch) is retried after 2 min
            rt = state.setdefault("ready_t", {})
            if state["done"][key] not in ("submitfail", "batched", "empty") or time.time() - rt.get(key, 0) < 120:
                continue
            log("READY-RETRY", gid, state["done"][key])
        g = gaps_by_id.get(gid)
        if g is None and STAGE_READY:          # not listed yet: keep the ready/ branch (the cloud opener waits for
            if state.setdefault("staged_ready", {}).get(gid) != sha or gid not in _STAGED:   # it too) and stage it on the fork now
                state["staged_ready"][gid] = sha
                try:
                    run(["git", "-C", TK, "fetch", "-q", "origin", sha], timeout=120)
                    mod0 = gid.replace("-", "_")
                    body0 = run(["git", "-C", TK, "show", f"{sha}:ready/{mod0}.lean"]).stdout
                    if body0:
                        p0 = os.path.join(HOME, "out", mod0 + ".lean")
                        with open(p0, "w") as f:
                            f.write(body0)
                        if early_ok(gid, body0, state):
                            threading.Thread(target=early_open, args=(gid, p0, key, state), daemon=True).start()
                        else:
                            threading.Thread(target=stage, args=(gid, p0), daemon=True).start()
                except Exception as e:
                    log("STAGE-FAIL", gid, repr(e)[:120])
            continue
        if g is None or (is_held(g, held) and not HELD_OK) or (_pr_open(g) and not _all_rivals_oversized(g)):
            why = "not posted" if g is None else ("held by someone" if is_held(g, held) and not HELD_OK else "PR open")
            log("READY-DROP", gid, why)
            state["done"][key] = "dropped"
            run(["git", "-C", TK, "push", "-q", "origin", "--delete", f"ready/{gid}"], timeout=120)
            continue
        # cloud PR (fork Actions workflow cloud-pr.yml, worker/ready.sh pushes the same file to the fork): give it
        # READY_GRACE s from our first sighting, then never push over a PR it opened (exact head lookup, no search lag)
        first = state.setdefault("ready_first", {}).setdefault(key, time.time())
        if time.time() - first < READY_GRACE and gid not in _STAGED:   # staged by us: no grace, fire at listing
            continue
        cu = _cloud_pr(gid)
        if cu:
            log("READY-CLOUD", gid, cu)
            state["done"][key] = "cloud"; state["ready_first"].pop(key, None)
            run(["git", "-C", TK, "push", "-q", "origin", "--delete", f"ready/{gid}"], timeout=120)
            continue
        state["ready_first"].pop(key, None)
        run(["git", "-C", TK, "fetch", "-q", "origin", sha], timeout=300)   # no --depth: would make the clone shallow
        mod = gid.replace("-", "_")
        body = run(["git", "-C", TK, "show", f"{sha}:ready/{mod}.lean"]).stdout
        if not body:     # value steps: ready/V_meta_N__kK.lean
            names = [x for x in run(["git", "-C", TK, "ls-tree", "--name-only", sha, "ready/"]).stdout.split()
                     if x.endswith(".lean")]
            if len(names) == 1:
                mod = os.path.basename(names[0])[:-5]
                body = run(["git", "-C", TK, "show", f"{sha}:{names[0]}"]).stdout
        if not body:
            state["done"][key] = "empty"; state.setdefault("ready_t", {})[key] = time.time(); continue
        if is_template(body) and g.get("statement"):   # TEMPLATE variant: listed statement + module (scanned at fire)
            body = fill_template(body, g["statement"], mod)
        path = os.path.join(HOME, "out", mod + ".lean")
        with open(path, "w") as f:
            f.write(body)
        state["seen"].setdefault(gid, time.time())
        bj = state.get("bg", {}).pop(gid, None)       # a ready/ file wins over our own background job on the step
        if bj:
            _bg_kill(bj); log("BG-SUPERSEDED", gid, bj.get("fam"), "ready/ file arrived")

        def after(res, key=key, gid=gid):
            state["done"][key] = res
            state.setdefault("ready_t", {})[key] = time.time()
            if res in ("submitted", "race", "formatfail"):
                run(["git", "-C", TK, "push", "-q", "origin", "--delete", f"ready/{gid}"], timeout=120)
        if batch is not None:              # all ready/ branches of a round go out in parallel
            state["done"][key] = "batched"
            state.setdefault("ready_t", {})[key] = time.time()
            batch.append((g, Ready, path, time.time()), after)
        else:
            after(handle_file(g, Ready, args, state, path))


# EARLY lane (Lead 12:06): a ready/ file for a step the feed proposed but the desk has not listed yet goes out as a PR
# at once (no lease, flat 10, no desk call) when nobody has filed it; rivals take these from the feed within minutes.
# WATCH_EARLY: "families" (default: mask witnesses and nocirc, statements on a Fin n testBit mask), "all", "off".
EARLY = os.environ.get("WATCH_EARLY", "off")   # off 12:22 UTC 26 Nov: intake REFUSED #25615, step not on the desk
EARLY_RE = re.compile(r"PEqualNP\.Represents\.Represents \(fun u v : Fin \d+ => \(\d+ : ℕ\)\.testBit")
_EARLY_THM = re.compile(r"^theorem PEqualNP\.Outside\.\S+\s*:\s*(.*?)\s*:=", re.M | re.S)


_EARLY_FILE = os.path.join(HOME, "early_done.json")
try:                     # steps whose PR the EARLY lane opened (no claim at listing until the late-lease probe)
    _EARLY_DONE = set(json.load(open(_EARLY_FILE)))
except Exception:
    _EARLY_DONE = set()


def early_stmt_ok(gid, statement):
    """EARLY applies to this statement (WATCH_EARLY) and no rival filed the step"""
    if EARLY == "off" or (EARLY != "all" and not EARLY_RE.search(statement or "")):
        return False
    if rival_recent(gid) or gid in taken_txt():
        log("EARLY-SKIP", gid, "a rival already filed it"); return False
    return True


def early_ok(gid, body, state):
    if gid in state.setdefault("early", {}):
        return False
    m = _EARLY_THM.search(body or "")
    ok = bool(m) and early_stmt_ok(gid, m.group(1)) if EARLY != "all" or m else early_stmt_ok(gid, "")
    if not ok and m and EARLY_RE.search(m.group(1)):
        state["early"][gid] = "rival"
    return ok


def early_submit(gid, path, imports=None, statement=None):
    """stage the fork branch (format scan) and open the PR now: no lease, no desk call. (url or None, why)"""
    u = _cloud_pr(gid)
    if u:
        return u, "ours already"
    stage(gid, path, imports, statement)    # a no-op when this exact file is staged already
    if _STAGED.get(gid) != run(["git", "-C", REPO, "hash-object", path]).stdout.strip():
        return None, "format scan or staging failed (see STAGE-*)"
    url, why = submit(gid, path, Ready.DESC, prio=0, kind="early")
    if url:
        _EARLY_DONE.add(gid)
        try:
            with open(_EARLY_FILE + ".tmp", "w") as f:
                json.dump(sorted(_EARLY_DONE), f)
            os.replace(_EARLY_FILE + ".tmp", _EARLY_FILE)
        except OSError:
            pass
    return url, why


def early_open(gid, path, key, state):
    """ready/ lane: an unlisted step's file goes out now"""
    state["early"][gid] = "opening"
    t0 = time.time()
    try:
        url, why = early_submit(gid, path)
    except Exception as e:
        url, why = None, repr(e)[:160]
    if url:
        state["early"][gid] = url; state["done"][key] = "submitted"
        log("EARLY-PR", gid, url, f"{time.time() - t0:.0f}s, not listed yet, no lease")
        run(["git", "-C", TK, "push", "-q", "origin", "--delete", f"ready/{gid}"], timeout=120)
    else:
        state["early"][gid] = "failed"
        log("EARLY-FAIL", gid, (why or "")[:160], "(staged: the PR fires at listing)")


def pr_ci_state(gid):
    """CI state of our open PR for step gid at its CURRENT head: accepted | failed | running | unchecked | none.
    The intake bot's verdict comment names the PR head commit it checked; workflow runs show 'running'."""
    r = run(["gh", "pr", "list", "--repo", UP, "--author", "Leg0shii", "--state", "open", "--search", f"{gid} in:title",
             "--json", "number,title,headRefOid,comments,statusCheckRollup"], timeout=120)
    try:
        prs = [p for p in json.loads(r.stdout) if p["title"].strip() == gid]
    except Exception:
        return "running"       # any doubt: do not push
    if not prs:
        return "none"
    p = prs[0]; head = p["headRefOid"]
    for c in reversed(p.get("comments") or []):
        b = c.get("body") or ""
        m = re.search(r"\*\*(ACCEPTED|REJECTED|REFUSED|FAULT)", b)
        if not m:
            continue
        cm = re.search(r"commit `([0-9a-f]{7,40})`", b)
        if cm and not head.startswith(cm.group(1)):
            break             # that verdict was for an older head
        return "accepted" if m.group(1) == "ACCEPTED" else "failed"
    if any((x.get("status") or "").upper() in ("IN_PROGRESS", "QUEUED", "PENDING") for x in (p.get("statusCheckRollup") or [])):
        return "running"
    return "unchecked"


def intake_fix(args, state):
    """fix/<ID> branches (worker/fixready.sh): a corrected file for a step whose PR we already opened. It is
    pushed as a new commit onto that PR's branch <ID> on our fork (rule: submit first, fix in the PR)."""
    out = run(["git", "-C", TK, "ls-remote", "origin", "refs/heads/fix/*"], timeout=120).stdout
    for line in out.splitlines():
        sha, ref = line.split()
        gid = ref.split("refs/heads/fix/")[1]
        key = f"fix:{gid}:{sha}"
        if key in state["done"]:
            continue
        mod = gid.replace("-", "_")
        run(["git", "-C", TK, "fetch", "-q", "origin", sha], timeout=300)
        body = run(["git", "-C", TK, "show", f"{sha}:fix/{mod}.lean"]).stdout
        if not body:     # value steps: fix/V_meta_N__kK.lean
            names = [x for x in run(["git", "-C", TK, "ls-tree", "--name-only", sha, "fix/"]).stdout.split()
                     if x.endswith(".lean")]
            if len(names) == 1:
                mod = os.path.basename(names[0])[:-5]
                body = run(["git", "-C", TK, "show", f"{sha}:{names[0]}"]).stdout
        rel = f"lean/PEqualNP/Outside/{mod}.lean"
        wt = os.path.join(HOME, "wt", "fix-" + gid)
        res = "nobranch"
        # rule: only fix a PR whose current head FAILED in CI or has not been checked yet; never one
        # that is ACCEPTED or being checked (a new commit would requeue it and throw the verdict away)
        ci = pr_ci_state(gid)
        if ci in ("accepted", "running"):
            log("FIX-SKIP", gid, "PR head is", ci)
            state["done"][key] = "skip-" + ci
            continue
        if body and run(["git", "-C", REPO, "fetch", "-q", "origin", gid], timeout=300).returncode == 0:
            run(["git", "-C", REPO, "worktree", "remove", "--force", wt])
            if run(["git", "-C", REPO, "worktree", "add", "-q", "--detach", wt, "FETCH_HEAD"], timeout=300).returncode == 0:
                try:
                    with open(os.path.join(wt, rel), "w") as f:
                        f.write(body)
                    run(["git", "-C", wt, "add", rel])
                    staged = run(["git", "-C", wt, "diff", "--cached", "--name-only"]).stdout.split()
                    if staged == [rel]:
                        run(["git", "-C", wt, "-c", "user.name=Leg0shii", "-c", "user.email=46093332+Leg0shii@users.noreply.github.com",
                             "commit", "-qm", f"{gid}: fix after CI"])
                        r = run(["git", "-C", wt, "push", "-q", "origin", f"HEAD:{gid}"], timeout=300)
                        res = "pushed" if r.returncode == 0 else "pushfail"
                    else:
                        res = "nochange" if not staged else "badstage"
                finally:
                    run(["git", "-C", REPO, "worktree", "remove", "--force", wt])
        log("FIX", gid, res)
        state["done"][key] = res
        if res in ("pushed", "nochange", "nobranch"):
            run(["git", "-C", TK, "push", "-q", "origin", "--delete", f"fix/{gid}"], timeout=120)


_ALERT_T = [0.0]


def pr_alerts(state):
    """Flag our own PRs that were refused/rejected/faulted by the intake bot or closed without merge (so that
    we notice this ourselves). Every 5 min; each (PR, verdict) once: PR-ALERT in watch.log + alerts.jsonl."""
    if time.time() - _ALERT_T[0] < 300:
        return
    _ALERT_T[0] = time.time()
    r = run(["gh", "pr", "list", "--repo", UP, "--author", "Leg0shii", "--state", "all", "--limit", "40",
             "--json", "number,title,state,comments"], timeout=120)
    if r.returncode:
        return
    seen = state.setdefault("pr_alerts", {})
    for p in json.loads(r.stdout):
        last = (p["comments"][-1]["body"] if p["comments"] else "") or ""
        bad = re.search(r"\*\*(REFUSED|REJECTED|FAULT)[^*]*\*\*", last)
        closed = p["state"] == "CLOSED"
        if not bad and not closed:
            continue
        why = (bad.group(0).strip("*") if bad else "") or "closed without merge"
        if closed and bad is None:
            why = "closed without merge: " + " ".join(last.split())[:160]
        key = f'{p["number"]}:{p["state"]}:{why[:60]}'
        if key in seen:
            continue
        seen[key] = time.time()
        log("PR-ALERT", f'#{p["number"]}', p["title"], p["state"], why[:220])
        with open(os.path.join(HOME, "alerts.jsonl"), "a") as f:
            f.write(json.dumps({"t": time.strftime("%Y-%m-%d %H:%M:%S"), "pr": p["number"], "step": p["title"],
                                "state": p["state"], "why": why}) + "\n")


BG_MAX = int(os.environ.get("WATCH_BG_MAX", "12"))           # slow generators running at once
BG_TIMEOUT = int(os.environ.get("WATCH_BG_TIMEOUT", "900"))   # a job older than this (or its family TIMEOUT) is killed: nogen
FAMILY_CAP = {"sixinput": 16}                                  # slow families: at most this many jobs each (memory guard decides)
FRESH_S = int(os.environ.get("WATCH_FRESH_S", "180"))         # a step posted this recently is fresh: it never waits for a slot
FRESH_EXTRA = int(os.environ.get("WATCH_FRESH_EXTRA", "6"))   # extra slots only fresh steps may use
_WAITED = set()                                               # fresh steps already logged as waiting
FEED = None                                                   # watch/feed.Feed (early start), set in main()
_BG_PROC = {}                                                 # gid -> Popen (this process only)


def _alive(pid):
    try:
        with open(f"/proc/{pid}/stat") as f:
            return f.read().split(") ")[-1][:1] not in ("Z", "X")
    except OSError:
        return False


def _bg_kill(job):
    try:
        os.killpg(job["pid"], 15)
    except OSError:
        pass


def bg_reap():
    for gid, p in list(_BG_PROC.items()):
        if p.poll() is not None:
            del _BG_PROC[gid]
    try:
        while os.waitpid(-1, os.WNOHANG)[0]:      # children of an earlier exec of this process
            pass
    except ChildProcessError:
        pass


def _job_timeout(job):
    return int(job.get("timeout") or BG_TIMEOUT)


def _preempt_one(state, gaps_by_id, held):
    """Rule: a new batch never waits behind old jobs. Kill the least useful running job: first one whose
    step a rival already holds a PR on (or that is gone/withdrawn), else the oldest job running > 10 min."""
    jobs = state.get("bg", {})
    live = [(gid, j) for gid, j in jobs.items() if _alive(j["pid"])]
    def useless(gid):
        g = gaps_by_id.get(gid)
        return g is None or (_pr_open(g) and not _all_rivals_oversized(g))
    pick = next(((gid, j) for gid, j in live if useless(gid)), None)
    if pick is None:
        old = sorted((j["t"], gid, j) for gid, j in live if time.time() - j["t"] > 600)
        pick = (old[0][1], old[0][2]) if old else None
    if pick is None:
        return False
    gid, j = pick
    _bg_kill(j); jobs.pop(gid, None)
    state["done"][gid] = "nogen"
    log("BG-PREEMPT", gid, j["fam"], f"ran {time.time() - j['t']:.0f}s", "for a fresh step")
    return True


_STATE_LOCK = threading.RLock()     # the fast lane thread and the round share `state`
FASTLANE = os.environ.get("WATCH_FASTLANE", "1") != "0"


def bg_start(g, fam, state, fresh=False, gaps_by_id=None, held=None):
    with _STATE_LOCK:
        if _pr_open(g) and os.environ.get("WATCH_GEN_BACKUPS", "0") != "1":
            return False      # Lead: no generator job for a step a rival already PR'd (backups come from files we have)
        return _bg_start(g, fam, state, fresh, gaps_by_id, held)


def _bg_start(g, fam, state, fresh=False, gaps_by_id=None, held=None):
    """Start fam.generate(g) detached (watch/bggen.py). False if no slot is free. A fresh step (posted in the
    last FRESH_S s) may use FRESH_EXTRA extra slots and may preempt a stale job."""
    jobs = state.setdefault("bg", {})
    n = sum(_alive(j["pid"]) for j in jobs.values())
    # per-family cap, so one slow family cannot starve the others (family MAX_JOBS, else FAMILY_CAP, else BG_MAX)
    cap = int(getattr(fam, "MAX_JOBS", 0) or FAMILY_CAP.get(fam.NAME, BG_MAX))
    if sum(_alive(j["pid"]) for j in jobs.values() if j.get("fam") == fam.NAME) >= cap:
        return False
    if n >= BG_MAX + (FRESH_EXTRA if fresh else 0):
        if not (fresh and gaps_by_id is not None and _preempt_one(state, gaps_by_id, held or {})):
            if fresh and g["id"] not in _WAITED:
                _WAITED.add(g["id"]); log("BG-WAIT", g["id"], fam.NAME, f"{n} jobs running, no stale job to preempt")
            return False
    try:    # the PC: keep 4 GB + the family's memory available and the load below 20 (24 cores), else wait
        mem = {l.split(":")[0]: int(l.split()[1]) for l in open("/proc/meminfo")}
        need = int(os.environ.get("WATCH_BG_MIN_FREE_KB", str(4 << 20))) + int(float(getattr(fam, "MEM_GB", getattr(fam, "LP_MEM", 1))) * (1 << 20))
        if mem.get("MemAvailable", 1 << 30) < need or os.getloadavg()[0] > float(os.environ.get("WATCH_BG_MAX_LOAD", "20")):
            if fresh and g["id"] not in _WAITED:
                _WAITED.add(g["id"]); log("BG-WAIT", g["id"], fam.NAME, "memory/load guard")
            return False
    except Exception:
        pass
    gid = g["id"]; d = os.path.join(HOME, "bg"); os.makedirs(d, exist_ok=True)
    sp, rp = os.path.join(d, gid + ".step.json"), os.path.join(d, gid + ".result.json")
    for x in (rp, rp + ".tmp"):
        if os.path.exists(x):
            os.remove(x)
    with open(sp, "w") as f:
        json.dump(g, f)
    out = os.path.join(HOME, "out", gid.replace("-", "_") + ".lean")
    p = subprocess.Popen([sys.executable, os.path.join(TK, "watch", "bggen.py"), fam.NAME, sp, out, rp], cwd=TK,
                         stdout=subprocess.DEVNULL, stderr=open(os.path.join(HOME, "bggen.err"), "a"),
                         start_new_session=True)
    _BG_PROC[gid] = p
    jobs[gid] = {"fam": fam.NAME, "pid": p.pid, "t": time.time(), "result": rp,
                 "timeout": int(getattr(fam, "TIMEOUT", 0) or BG_TIMEOUT)}
    log("BG-START", gid, fam.NAME, "pid", p.pid)
    return True


def bg_poll(g, args, state, fams, batch=None):
    """A finished background job: format, race-check, submit (fast). None while it is still running."""
    gid = g["id"]; job = state["bg"][gid]
    rp = job["result"]
    if not os.path.exists(rp):
        if _alive(job["pid"]) and time.time() - job["t"] < _job_timeout(job):
            return None
        _bg_kill(job); del state["bg"][gid]
        log("BG-LOST" if time.time() - job["t"] < _job_timeout(job) else "BG-TIMEOUT", gid, job["fam"])
        return "nogen"
    res = json.load(open(rp)); del state["bg"][gid]
    if res.get("err"):
        log("GENFAIL", gid, job["fam"], res["err"])
        return "genfail"
    if not res.get("ok") or not os.path.exists(res["ok"]):
        log("NOGEN", gid, job["fam"], f"{res.get('secs')}s")
        return "nogen"
    fam = next((m for m in fams if m.NAME == job["fam"]), None) or Ready
    log("GEN", gid, job["fam"], f"{res.get('secs')}s (background)", os.path.getsize(res["ok"]), "bytes")
    if batch is not None:
        batch.append((g, fam, res["ok"], job["t"])); return "batched"
    return handle_file(g, fam, args, state, res["ok"])


_AM_T = [0.0]
AM_PREFIXES = ("watch/families/", "cache/", "table/", "wiki/")


def automerge(state):
    """Builders cannot push to main from the cloud, so branches fam-* / cache-* that
    touch only watch/families/, cache/, table/ or wiki/ are merged into main here when the merged tree passes
    --selftest (AUTOMERGE / AUTOMERGE-SKIP). Works in its own clone ($WATCH_HOME/amclone), never in the watcher's
    checkout; self_update then picks it up."""
    if time.time() - _AM_T[0] < 30:
        return
    _AM_T[0] = time.time()
    out = run(["git", "-C", TK, "ls-remote", "origin", "refs/heads/fam-*", "refs/heads/cache-*"], timeout=120).stdout
    seen = state.setdefault("automerge", {})
    todo = [(l.split()[0], l.split()[1].split("refs/heads/")[1]) for l in out.splitlines() if l.strip()]
    todo = [(sha, br) for sha, br in todo if seen.get(br) != sha]
    if not todo:
        return
    am = os.path.join(HOME, "amclone")
    if not os.path.isdir(os.path.join(am, ".git")):
        run(["git", "clone", "-q", "--shared", TK, am], timeout=300)
        run(["git", "-C", am, "remote", "set-url", "origin", run(["git", "-C", TK, "remote", "get-url", "origin"]).stdout.strip()])
    ident = ["-c", "user.name=Leg0shii", "-c", "user.email=46093332+Leg0shii@users.noreply.github.com"]
    for sha, br in todo:
        seen[br] = sha
        if run(["git", "-C", am, "fetch", "-q", "origin", "main", br], timeout=300).returncode:
            log("AUTOMERGE-SKIP", br, "fetch failed"); continue
        files = run(["git", "-C", am, "diff", "--name-only", f"origin/main...{sha}"]).stdout.split()
        bad = [f for f in files if not f.startswith(AM_PREFIXES)]
        if not files or bad:
            log("AUTOMERGE-SKIP", br, sha[:8], "outside the allowed paths:" if bad else "no changes", " ".join(bad[:5]))
            continue
        run(["git", "-C", am, "checkout", "-q", "-B", "main", "origin/main"])
        m = run(["git", "-C", am] + ident + ["merge", "--no-edit", "-q", sha])
        if m.returncode:
            run(["git", "-C", am, "merge", "--abort"])
            log("AUTOMERGE-SKIP", br, sha[:8], "merge conflict"); continue
        t = run([sys.executable, os.path.join(am, "watch", "watch.py"), "--selftest"], timeout=180)
        if t.returncode or "SELFTEST OK" not in t.stdout:
            log("AUTOMERGE-SKIP", br, sha[:8], "selftest failed:", (t.stdout + t.stderr).strip()[-200:]); continue
        pu = run(["git", "-C", am, "push", "-q", "origin", "main"], timeout=300)
        log("AUTOMERGE" if pu.returncode == 0 else "AUTOMERGE-SKIP", br, sha[:8], f"{len(files)} files",
            t.stdout.strip()[-120:] if pu.returncode == 0 else "push failed: " + pu.stderr.strip()[:150])


_MERGED = {"t": 0.0, "bins": {}}


def _stats_md():
    """Report: per 10 min (local time) our PRs opened as first in line vs backup, and our PRs merged."""
    bins = collections.OrderedDict()
    try:
        with open(os.path.join(HOME, "watch.log"), errors="replace") as f:
            for l in f:
                if " SUBMIT " not in l or not l.startswith(time.strftime("%Y-%m-%d")):
                    continue
                b = l[11:15] + "0"
                k = "backup" if "[backup]" in l else ("first" if "[first]" in l else "untagged")
                bins.setdefault(b, collections.Counter())[k] += 1
    except OSError:
        pass
    if time.time() - _MERGED["t"] > 600:
        _MERGED["t"] = time.time()
        r = run(["gh", "pr", "list", "--repo", UP, "--author", "Leg0shii", "--state", "merged", "--limit", "300",
                 "--search", "merged:>=" + time.strftime("%Y-%m-%d"), "--json", "mergedAt"], timeout=120)
        try:
            mb = collections.Counter()
            for p in json.loads(r.stdout):
                t = time.localtime(time.mktime(time.strptime(p["mergedAt"], "%Y-%m-%dT%H:%M:%SZ")) - time.timezone)
                mb[time.strftime("%H:%M", t)[:4] + "0"] += 1
            _MERGED["bins"] = dict(mb)
        except Exception:
            pass
    keys = sorted(set(bins) | set(_MERGED["bins"]))[-36:]
    out = ["# PR counts per 10 min (PC watcher, local time)", "",
           "first = no rival PR on the step when ours opened; backup = a rival PR existed; untagged = before 18:25", "", "```"]
    for k in keys:
        c = bins.get(k, collections.Counter())
        out.append(f"{k} first={c['first']} backup={c['backup']}" + (f" untagged={c['untagged']}" if c['untagged'] else "")
                   + f" merged={_MERGED['bins'].get(k, 0)}")
    return "\n".join(out + ["```", ""])


_GB = {}     # family -> time of the last GEN-BROKEN alert


def gen_broken_check():
    """Lead: a dead generator must show within a minute. 3 failures in a row of one family (NOGEN/GENFAIL, also the
    feed's FEED-NOGEN), each under 1 s, with no success in between -> GEN-BROKEN line (once per family per 30 min)."""
    try:
        with open(os.path.join(HOME, "watch.log"), errors="replace") as f:
            tail = f.readlines()[-3000:]
    except OSError:
        return
    runs = {}
    # a deliberate refusal ("<fam>: NOGEN <gid> <reason>" on the family's stderr, e.g. findgen "n too big for decide")
    # is the family working as meant, not a dead generator: such NOGENs neither count nor reset the run
    told = set()
    for ep in (os.path.join(HOME, "bggen.err"), os.path.join(HOME, "early", "bggen.err")):
        try:
            with open(ep, errors="replace") as f:
                for l in f.readlines()[-3000:]:
                    m = re.match(r"(\w+): NOGEN (L-meta-\d+) \S", l)
                    if m:
                        told.add(m.groups())
        except OSError:
            pass
    rx = re.compile(r" (FEED-NOGEN|NOGEN|GENFAIL|GEN|FEED-READY) (L-meta-\d+) (\w+)(?: ([\d.]+)s)?")
    for l in tail:
        m = rx.search(l)
        if not m:
            continue
        kind, gid, fam, secs = m.groups()
        if kind in ("GEN", "FEED-READY"):
            runs[fam] = []; continue
        if kind in ("NOGEN", "FEED-NOGEN") and (fam, gid) in told:
            continue
        if secs is not None and float(secs) < 1.0:
            runs.setdefault(fam, []).append((l[:19], gid))
        else:
            runs[fam] = []
    for fam, r in runs.items():
        try:                                   # a run whose last failure is over 30 min old is not news any more
            fresh = time.time() - time.mktime(time.strptime(r[-1][0], "%Y-%m-%d %H:%M:%S")) < 1800 if r else False
        except ValueError:
            fresh = True
        if len(r) >= 3 and fresh and time.time() - _GB.get(fam, 0) > 1800:
            _GB[fam] = time.time()
            log("GEN-BROKEN", fam, f"{len(r)} failures in a row under 1 s, last {r[-1][1]} at {r[-1][0][11:]}",
                "(check the family's stderr: bggen.err / early/bggen.err)")


_ST_T = [0.0, ""]


def push_status():
    """Every 2 min: the last 300 problem lines of watch.log (PR-ALERT = CI fail/refusal/close, FORMAT-FAIL, SUBMIT-FAIL,
    GENFAIL, READY-DROP, BG-TIMEOUT) as alerts.md on pnp-toolkit branch status/alerts, for the cloud workers.
    Plumbing only (no checkout), one commit per change, force-pushed."""
    if time.time() - _ST_T[0] < 120:
        return
    _ST_T[0] = time.time()
    pat = re.compile(r" (PR-ALERT|FORMAT-FAIL|SUBMIT-FAIL|GENFAIL|READY-DROP|BG-TIMEOUT|PR-RETRY|STOP|STOP-CLEARED|DESK-PAUSE|GEN-BROKEN|STAGE-SCAN-FAIL|BATCH-NO-ASK|BATCH-UNKNOWN|BATCH-ON|BATCH-OFF|DRILL|ASK-TRIAL-OFF|ASK-HANDED|SITE-MINTED|SITE-YES|SITE-NOGEN|STOPDRILL|DESK-RATE) ")
    try:
        with open(os.path.join(HOME, "watch.log"), errors="replace") as f:
            lines = [l.rstrip() for l in f.readlines()[-20000:] if pat.search(l)][-300:]
    except OSError:
        return
    stats = _stats_md()
    try:                                  # wave timeline (Lead delta 9): seen -> first job / file / PR, 100th PR
        sys.path.insert(0, os.path.join(TK, "watch")); import wavetl
        with open(os.path.join(HOME, "watch.log"), errors="replace") as f:
            stats += "\n" + wavetl.md(f.readlines()[-200000:])
    except Exception as e:
        stats += f"\n(wave timeline failed: {e!r})\n"
    body = (stats + "\n# watcher alerts (" + ("CLOUD BACKUP" if BACKUP else "PC") + ", newest last)\n\nUpdated " + time.strftime("%Y-%m-%d %H:%M:%S %Z") +
            ". Kinds: PR-ALERT (CI verdict REFUSED/REJECTED/FAULT or PR closed), FORMAT-FAIL (guards/CONTRIBUTING "
            "before push), SUBMIT-FAIL, GENFAIL, READY-DROP, BG-TIMEOUT, PR-RETRY.\n\n```\n" + "\n".join(lines) + "\n```\n")
    if body.split("\n", 3)[-1] == _ST_T[1]:
        return
    blob = subprocess.run(["git", "-C", TK, "hash-object", "-w", "--stdin"], input=body, capture_output=True, text=True).stdout.strip()
    tree = subprocess.run(["git", "-C", TK, "mktree"], input=f"100644 blob {blob}\talerts.md\n", capture_output=True, text=True).stdout.strip()
    env = dict(os.environ, GIT_AUTHOR_NAME="Leg0shii", GIT_COMMITTER_NAME="Leg0shii",
               GIT_AUTHOR_EMAIL="46093332+Leg0shii@users.noreply.github.com", GIT_COMMITTER_EMAIL="46093332+Leg0shii@users.noreply.github.com")
    c = run(["git", "-C", TK, "commit-tree", tree, "-m", "watcher alerts"], env=env).stdout.strip()
    if c and run(["git", "-C", TK, "push", "-q", "-f", "origin", f"{c}:refs/heads/{STATUS_REF}"], timeout=120).returncode == 0:
        _ST_T[1] = body.split("\n", 3)[-1]


# Listing lags (Lead 12:27, read only, no extra desk reads): first time each NEW step id is seen in desk/status (the
# fast lane's one cached read per 15 s), in gaps.json (5 s ETag), and its feed proposal time (the feed has no listing
# event: lemma_proposed / checked / refuted / retired only; taken from the shared poller's /tmp/pnp-feed.json). The
# ids present at the first read of each source are the baseline (no line). A line is written when both desk sources
# have the id, or after 15 min with the missing one blank. $WATCH_HOME/listing-lags.tsv, pushed as status/listing-lags.
LAG_REF = "status/listing-lags"
_LAG = {"base": {}, "ids": {}, "feed": {}, "feed_m": 0.0, "pushed": "", "t": 0.0}
_LAG_LOCK = threading.Lock()


def _lag_feed():
    p = os.environ.get("FEEDPOLL_OUT", "/tmp/pnp-feed.json")
    try:
        m = os.path.getmtime(p)
        if m != _LAG["feed_m"]:
            _LAG["feed_m"] = m
            for x in json.load(open(p)).get("gaps", []):
                if x.get("id") and x.get("proposed_at"):
                    _LAG["feed"][x["id"]] = x["proposed_at"]
    except Exception:
        pass


def lag_note(src, ids):
    """src 'status' or 'gaps': the full id list of this read."""
    now = time.time()
    try:
        _lag_feed()
        with _LAG_LOCK:
            if src not in _LAG["base"]:
                _LAG["base"][src] = True
                for i in ids:
                    _LAG["ids"].setdefault(i, {"old": True})
                return
            fresh = []
            for i in ids:
                e = _LAG["ids"].setdefault(i, {})
                if not e.get("old") and src not in e:
                    if not any(k in e for k in ("status", "gaps")):
                        fresh.append(i)
                    e[src] = now
            _lag_write(now)
            if fresh:
                _LISTED.extend(f"{i} {now:.0f} {src}" for i in fresh)
                del _LISTED[:-2000]
        if fresh:
            threading.Thread(target=push_listed, daemon=True).start()
    except Exception as ex:
        log("LAG-ERROR", repr(ex)[:120])


def _lag_write(now):
    path = os.path.join(HOME, "listing-lags.tsv")
    new = not os.path.exists(path)
    rows = []
    for i, e in _LAG["ids"].items():
        if e.get("old") or e.get("done") or not any(k in e for k in ("status", "gaps")):
            continue
        first = min(e[k] for k in ("status", "gaps") if k in e)
        if ("status" in e and "gaps" in e) or now - first > 900:
            e["done"] = True
            st, gp = e.get("status"), e.get("gaps")
            f = lambda t: time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(t)) if t else ""
            lead = f"{gp - st:.0f}" if st and gp else ""
            fp = _LAG["feed"].get(i, "")
            try:
                import calendar
                fl = f"{first - calendar.timegm(time.strptime(fp[:19], '%Y-%m-%dT%H:%M:%S')):.0f}" if fp else ""
            except ValueError:
                fl = ""
            rows.append(f"{i}\t{fp}\t{f(st)}\t{f(gp)}\t{lead}\t{fl}\n")
    if rows:
        with open(path, "a") as fh:
            if new:
                fh.write("id\tfeed_proposed_utc\tdesk_status_first_utc\tgaps_json_first_utc\tstatus_lead_s(gaps-status)\t"
                         "proposed_to_first_listing_s\n")
            fh.writelines(rows)
        for r in rows:
            log("LISTING-LAG", r.strip().replace("\t", " | "))


_LISTED = []                       # "L-meta-N first_seen_epoch source" (desk/status or gaps.json, whichever first)
_LISTED_LOCK = threading.Lock()


def push_listed():
    """Lead 12:29: the earliest listing signal per new step, toolkit ref status/listed (listed.txt), pushed at once so
    the cloud ready-wait fires on it. Feed lemma_proposed is NOT a listing (the intake refuses unlisted steps)."""
    with _LISTED_LOCK:                 # one push at a time; a later push carries every line
        body = "\n".join(_LISTED) + "\n"
        try:
            blob = subprocess.run(["git", "-C", TK, "hash-object", "-w", "--stdin"], input=body, capture_output=True, text=True).stdout.strip()
            tree = subprocess.run(["git", "-C", TK, "mktree"], input=f"100644 blob {blob}\tlisted.txt\n", capture_output=True, text=True).stdout.strip()
            env = dict(os.environ, GIT_AUTHOR_NAME="Leg0shii", GIT_COMMITTER_NAME="Leg0shii",
                       GIT_AUTHOR_EMAIL="46093332+Leg0shii@users.noreply.github.com", GIT_COMMITTER_EMAIL="46093332+Leg0shii@users.noreply.github.com")
            c = run(["git", "-C", TK, "commit-tree", tree, "-m", "listing signals"], env=env).stdout.strip()
            if c:
                run(["git", "-C", TK, "push", "-q", "-f", "origin", f"{c}:refs/heads/status/listed"], timeout=60)
        except Exception as ex:
            log("LISTED-PUSH-FAIL", repr(ex)[:120])


def push_lags():
    """Every 2 min if changed: listing-lags.tsv to toolkit branch status/listing-lags (plumbing, force-pushed)."""
    if time.time() - _LAG["t"] < 120:
        return
    _LAG["t"] = time.time()
    try:
        body = open(os.path.join(HOME, "listing-lags.tsv")).read()
    except OSError:
        return
    if body == _LAG["pushed"]:
        return
    blob = subprocess.run(["git", "-C", TK, "hash-object", "-w", "--stdin"], input=body, capture_output=True, text=True).stdout.strip()
    tree = subprocess.run(["git", "-C", TK, "mktree"], input=f"100644 blob {blob}\tlisting-lags.tsv\n", capture_output=True, text=True).stdout.strip()
    env = dict(os.environ, GIT_AUTHOR_NAME="Leg0shii", GIT_COMMITTER_NAME="Leg0shii",
               GIT_AUTHOR_EMAIL="46093332+Leg0shii@users.noreply.github.com", GIT_COMMITTER_EMAIL="46093332+Leg0shii@users.noreply.github.com")
    c = run(["git", "-C", TK, "commit-tree", tree, "-m", "listing lags"], env=env).stdout.strip()
    if c and run(["git", "-C", TK, "push", "-q", "-f", "origin", f"{c}:refs/heads/{LAG_REF}"], timeout=120).returncode == 0:
        _LAG["pushed"] = body


def start_fastlane(args, state, fams):
    """Lead (17:48 UTC): a wave must not wait for the round. Every 5 s, independent of the round: (1) read gaps.json,
    (2) for steps not seen before, highest id first: a store/cache hit (family fast()) is generated and submitted at
    once; a background family gets a job at once (fresh: may preempt); steps with a rival PR get no job, (3) every
    finished background job is harvested and submitted (formatscan, race check, PR gate) in its own thread."""
    import concurrent.futures as _cf
    pool = _cf.ThreadPoolExecutor(int(os.environ.get("WATCH_FAST_PAR", "8")))
    inflight = set()
    held = {"t": 0, "v": {}}
    ready_busy = {"on": False}
    etag = {"v": None, "gaps": None, "t": 0.0}

    def _idn(gid):
        m = re.search(r"(\d+)$", gid); return int(m.group(1)) if m else 0

    def submit_file(g, fam, out, gid):
        try:
            r = handle_file(g, fam, args, state, out)
        except Exception as e:
            log("FAST-ERROR", gid, repr(e)[:160]); r = "error"
        with _STATE_LOCK:
            state["done"][gid] = r
            if r in ("genfail", "submitfail"):
                state.setdefault("genfail_t", {})[gid] = time.time()
            inflight.discard(gid)

    def gen_fast(g, fam, gid):
        out = os.path.join(HOME, "out", gid.replace("-", "_") + ".lean")
        try:
            ok = fam.generate(g, out)
        except Exception as e:
            log("GENFAIL", gid, fam.NAME, repr(e)[:160])
            with _STATE_LOCK:
                state["done"][gid] = "genfail"; state.setdefault("genfail_t", {})[gid] = time.time(); inflight.discard(gid)
            return
        if not ok:
            log("NOGEN", gid, fam.NAME, "(fast lane)")
            with _STATE_LOCK:
                state["done"][gid] = "nogen"; inflight.discard(gid)
            return
        log("GEN", gid, fam.NAME, "(fast lane)")
        submit_file(g, fam, ok if isinstance(ok, str) else out, gid)

    asker = None
    site = None
    if True:                     # GATEWAY v1: asks do not exist (asknext.py deleted); site feed + alerts stay

        def _fastfam(g):
            return next((m for m in fams if getattr(m, "fast", None) and _try(m.match, g) and _try(m.fast, g)), None)

        def _seems_false(g):
            f = next((m for m in fams if getattr(m, "seems_false", None) and _try(m.match, g)), None)
            return bool(f and _try(f.seems_false, g))

        def _alert(kind, why):
            log(kind, why)
            try:                         # team bus (comms, WATCH_BUS=1): channel alert, `KIND id` (ids only, fail open)
                import sitewatch as _swb
                ids = " ".join(re.findall(r"L-[a-z]+-\d+", why)[:6])
                key = kind if kind in ("BATCH-UNKNOWN", "SITE-YES", "SITE-MINTED") and not ids else kind + " " + ids
                if time.time() - _ALERT_PUB.get(key, 0) >= 600:     # comms 16:12: same KIND + ids at most once / 10 min
                    _ALERT_PUB[key] = time.time()
                    _swb.bus_pub("alert", (kind + " " + ids).strip())
            except Exception:
                pass
            try:
                with open(os.path.join(HOME, "alerts.jsonl"), "a") as f:
                    f.write(json.dumps({"t": time.strftime("%Y-%m-%d %H:%M:%S"), "kind": kind, "why": why}) + "\n")
            except OSError:
                pass

        try:                             # Lead 15:36: read-only site feed (head.json + live.json), pre-arm + SITE-* alerts
            import sitewatch as _sw
            site = _sw.Site(HOME, log, _alert, lambda g: _fastfam(g) is not None).start() \
                if os.environ.get("WATCH_SITE", "1") == "1" else None
        except Exception as e:
            site = None; log("SITE-ERROR", "sitewatch not started: " + repr(e)[:120])

    def loop():
        while True:
            t0 = time.time()
            try:
                # Lead 14:12: a conditional GET every 1 s (304 = no body); the full file only on a new ETag. The rest
                # of this pass (desk/status, ready/ intake, harvest) still runs every 5 s, or at once on a new file.
                code, et, gj = gaps_cond(etag["v"] if etag.get("gaps") is not None else None)
                if gj is not None:
                    etag.update(v=et, gaps=gj["gaps"], t=time.time())
                fresh_file = gj is not None
                if not fresh_file and etag.get("gaps") is not None and time.time() - etag.get("pass", 0) < 5:
                    time.sleep(max(0.0, (15 if _GAPS_STOP["slow"] else FAST_POLL) - (time.time() - t0)))
                    continue
                etag["pass"] = time.time()
                if etag.get("gaps") is None:
                    raise RuntimeError(f"no gaps.json yet (http {code})")
                gaps = etag["gaps"]
                if time.time() - held["t"] > 15:     # GATEWAY v1: held and points from the mirror, no desk/status read
                    _sg = [dict(x, held=(x.get("holders_now") or (1 if x.get("held_now") else 0)), points=x.get("weight", 0)) for x in gaps]
                    _POINTS.update({x["id"]: x.get("points", 0) for x in _sg})
                    lag_note("status", [x["id"] for x in _sg])
                    _HELD.clear(); _HELD.update({x["id"]: x.get("held", 0) for x in _sg})
                    try:                 # for leasesweep.py: the same read, no second desk/status read (gaps.json has no holders)
                        with open(os.path.join(HOME, "desk_held.json.tmp"), "w") as _f:
                            json.dump({"t": time.time(), "held": {k: v for k, v in _HELD.items() if v}}, _f)
                        os.replace(os.path.join(HOME, "desk_held.json.tmp"), os.path.join(HOME, "desk_held.json"))
                    except OSError:
                        pass
                    held["v"] = {x["id"]: x.get("held", 0) for x in _sg}; held["t"] = time.time()
                gbi = {g["id"]: g for g in gaps}
                if fresh_file:
                    _HOLDERS.clear(); _HOLDERS.update({g["id"]: g.get("holders_now") or 0 for g in gaps})
                lag_note("gaps", list(gbi))
                now = time.time()
                new = []
                with _STATE_LOCK:
                    for g in gaps:
                        if g["id"] not in state["seen"]:
                            state["seen"][g["id"]] = now; new.append(g)
                for g in _two_ends(new):
                    gid = g["id"]
                    if not ours_by_split(gid) and not _pr_open(g):
                        hf = next((m for m in fams if getattr(m, "fast", None) and _try(m.match, g) and _try(m.fast, g)), None)
                        if hf is not None:
                            def _handoff(g=g, hf=hf, gid=gid):
                                out = os.path.join(HOME, "out", gid.replace("-", "_") + ".lean")
                                try:
                                    ok = hf.generate(g, out)
                                    if ok:
                                        push_ready(gid, ok if isinstance(ok, str) else out)
                                except Exception as e:
                                    log("SPLIT-HANDOFF-FAIL", gid, repr(e)[:120])
                            pool.submit(_handoff)
                    if not candidate(g, held["v"], have=True):
                        continue
                    if FEED and FEED.owns(g):
                        continue        # the feed thread holds a file made before posting and submits it now
                    fam = next((m for m in fams if getattr(m, "fast", None) and _try(m.match, g) and _try(m.fast, g)), None)
                    if fam is not None:
                        with _STATE_LOCK:
                            inflight.add(gid); state["done"][gid] = "fastlane"
                        pool.submit(gen_fast, g, fam, gid)
                        continue
                    if _pr_open(g):
                        continue
                    fam = next((m for m in fams if getattr(m, "BACKGROUND", False) and _try(m.match, g)), None)
                    if fam is not None and bg_start(g, fam, state, True, gbi, held["v"]):
                        with _STATE_LOCK:
                            state["done"].pop(gid, None)
                if fresh_file and (os.environ.get("WATCH_BUS", "0") == "1" or os.path.exists(os.path.join(HOME, "bus_on"))):
                    try:                 # comms bus channel gaps: `list id,id,...` for ids new in this gaps.json
                        _ids = {g["id"] for g in gaps}
                        _new = sorted(_ids - _BUS_SEEN) if _BUS_SEEN else []
                        _BUS_SEEN.clear(); _BUS_SEEN.update(_ids)
                        if _new:
                            import sitewatch as _swb
                            for _line in bus_ranges(_new):    # comms 16:21: one publish per round, at most 2 lines
                                _swb.bus_pub("gaps", _line)
                    except Exception as e:
                        log("BUS-ERROR", repr(e)[:120])
                if site is not None and fresh_file:
                    try:
                        site.check_listed(gaps)
                    except Exception as e:
                        log("SITE-ERROR", repr(e)[:160])
                # ready/ files: every 5 s, all in parallel (they go first in the PR gate)
                if not args.no_ready and not ready_busy["on"]:
                    ready_busy["on"] = True
                    def _ready(gbi=gbi, hv=held["v"]):
                        try:
                            _OVERSIZE_BUDGET[0] = max(_OVERSIZE_BUDGET[0], 200)
                            rb = Batch(args, state)
                            intake_ready(args, state, gbi, hv, rb)
                            rb.results()
                        except Exception as e:
                            log("FAST-READY-ERROR", repr(e)[:200])
                        finally:
                            ready_busy["on"] = False
                    threading.Thread(target=_ready, daemon=True).start()
                # harvest finished background jobs
                with _STATE_LOCK:
                    jobs = list(state.get("bg", {}).items())
                for gid, job in jobs:
                    rp = job.get("result")
                    g = gbi.get(gid)
                    if g is None:
                        with _STATE_LOCK:
                            j = state["bg"].pop(gid, None)
                        if j:
                            _bg_kill(j); log("BG-DROP", gid, "not posted any more")
                        continue
                    if not rp or not os.path.exists(rp):
                        if not _alive(job["pid"]) or time.time() - job["t"] > _job_timeout(job):
                            with _STATE_LOCK:
                                j = state["bg"].pop(gid, None); state["done"][gid] = "nogen"
                            if j:
                                _bg_kill(j); log("BG-LOST" if time.time() - job["t"] < _job_timeout(job) else "BG-TIMEOUT", gid, job["fam"])
                        continue
                    with _STATE_LOCK:
                        if state["bg"].pop(gid, None) is None:
                            continue
                    try:
                        res = json.load(open(rp))
                    except Exception:
                        res = {"err": "unreadable result"}
                    if res.get("err"):
                        log("GENFAIL", gid, job["fam"], res["err"])
                        with _STATE_LOCK:
                            state["done"][gid] = "genfail"; state.setdefault("genfail_t", {})[gid] = time.time()
                        continue
                    if not res.get("ok") or not os.path.exists(res["ok"]):
                        log("NOGEN", gid, job["fam"], f"{res.get('secs')}s")
                        with _STATE_LOCK:
                            state["done"][gid] = "nogen"
                        continue
                    fam = next((m for m in fams if m.NAME == job["fam"]), None) or Ready
                    log("GEN", gid, job["fam"], f"{res.get('secs')}s (background, fast lane)", os.path.getsize(res["ok"]), "bytes")
                    with _STATE_LOCK:
                        inflight.add(gid); state["done"][gid] = "fastlane"
                    pool.submit(submit_file, g, fam, res["ok"], gid)
            except Exception as e:
                log("FAST-ERROR", repr(e)[:200])
            time.sleep(max(0.0, (15 if _GAPS_STOP["slow"] else FAST_POLL) - (time.time() - t0)))

    threading.Thread(target=loop, daemon=True).start()
    log("FASTLANE", "on")


_HB_T = [0.0, 0.0]


def push_heartbeat(state):
    """Every 60 s, unconditionally: branch status/heartbeat (status/backup-heartbeat for the cloud backup) with
    heartbeat.txt (unix time, host) and, every 5 min, state.json.xz (seen/done/queued/nogen_ver/bg ids) so the cloud
    backup (fork workflow backup.yml) starts from the PC's state. The backup stays idle while this is fresh."""
    now = time.time()
    if now - _HB_T[0] < 60:
        return
    _HB_T[0] = now
    hb = f"{int(now)} {os.uname().nodename} {'backup' if BACKUP else 'pc'}\n"
    ents = []
    blob = subprocess.run(["git", "-C", TK, "hash-object", "-w", "--stdin"], input=hb, capture_output=True, text=True).stdout.strip()
    ents.append(f"100644 blob {blob}\theartbeat.txt\n")
    sp = os.path.join(HOME, "state.json.xz")
    if now - _HB_T[1] > 300 and state is not None:
        try:                                 # the main loop may change state meanwhile: a failed snapshot waits a round
            import lzma
            snap = {k: dict(state.get(k, {})) for k in ("seen", "done", "queued", "nogen_ver")}
            snap["bg"] = sorted(list(state.get("bg", {})))
            with open(sp + ".tmp", "wb") as f:
                f.write(lzma.compress(json.dumps(snap).encode()))
            os.replace(sp + ".tmp", sp)
            _HB_T[1] = now
        except Exception as e:
            log("HEARTBEAT-STATE-ERROR", repr(e)[:120])
    if os.path.exists(sp):
        sb = run(["git", "-C", TK, "hash-object", "-w", sp]).stdout.strip()
        ents.append(f"100644 blob {sb}\tstate.json.xz\n")
    tree = subprocess.run(["git", "-C", TK, "mktree"], input="".join(ents), capture_output=True, text=True).stdout.strip()
    env = dict(os.environ, GIT_AUTHOR_NAME="Leg0shii", GIT_COMMITTER_NAME="Leg0shii",
               GIT_AUTHOR_EMAIL="46093332+Leg0shii@users.noreply.github.com", GIT_COMMITTER_EMAIL="46093332+Leg0shii@users.noreply.github.com")
    c = run(["git", "-C", TK, "commit-tree", tree, "-m", "heartbeat"], env=env).stdout.strip()
    if c:
        run(["git", "-C", TK, "push", "-q", "-f", "origin", f"{c}:refs/heads/{HEARTBEAT_REF}"], timeout=60)


_STATE = [None]


def bus_ranges(ids, most=2):
    """Bus channel gaps (comms 16:21 budget): new ids as at most `most` lines `list L-meta-A..B n=N` (largest runs of
    consecutive numbers first; the last line spans whatever is left, with its true count)."""
    nums = sorted({int(m.group(2)) for m in (re.fullmatch(r"(L-[a-z]+-)(\d+)", x) for x in ids) if m})
    pre = next((m.group(1) for m in (re.fullmatch(r"(L-[a-z]+-)(\d+)", x) for x in ids) if m), "L-meta-")
    runs = []
    for n in nums:
        if runs and n == runs[-1][1] + 1:
            runs[-1][1] = n
        else:
            runs.append([n, n])
    runs.sort(key=lambda r: -(r[1] - r[0]))
    keep, rest = runs[:most - 1], runs[most - 1:]
    out = [f"list {pre}{a}..{b} n={b - a + 1}" for a, b in sorted(keep)]
    if rest:
        a, b = min(r[0] for r in rest), max(r[1] for r in rest)
        out.append(f"list {pre}{a}..{b} n={sum(r[1] - r[0] + 1 for r in rest)}")
    return out


def _bus_st(line):
    """bus status line of this box (role pc), fail open, ids/numbers only"""
    try:
        if os.environ.get("WATCH_BUS", "0") != "1" and not os.path.exists(os.path.join(HOME, "bus_on")):
            return
        bp = os.environ.get("WATCH_BUS_PY") or os.path.join(TK, "watch", "bus.py")
        subprocess.Popen([sys.executable, "-I", bp, "st"] + line.split(" ", 1), stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    except Exception:
        pass


_ALERT_ONCE = {}


def _alert_once(kind, why, every=600):
    if time.time() - _ALERT_ONCE.get(kind, 0) < every:
        return
    _ALERT_ONCE[kind] = time.time()
    log(kind, why)
    try:
        import sitewatch as _swb
        _swb.bus_pub("alert", f"{kind} " + " ".join(re.findall(r"\d+", why)[:1]))
        with open(os.path.join(HOME, "alerts.jsonl"), "a") as f:
            f.write(json.dumps({"t": time.strftime("%Y-%m-%d %H:%M:%S"), "kind": kind, "why": why}) + "\n")
    except Exception:
        pass


def start_services(args):
    """Auto-merge and the status/alerts publisher run on their own 30 s timer thread, independent of round length
    (a long round left status/alerts stale and family/cache branches unmerged)."""
    ap = os.path.join(HOME, "automerge.json")

    # GATEWAY v1: the ask DRILL, STOP DRILL and desk-rate counter are gone; deskgate.py logs and counts every request

    def loop():
        while True:
            try:
                ast = {"automerge": json.load(open(ap))} if os.path.exists(ap) else {}
                if not args.no_update and not BACKUP:      # the cloud backup never merges toolkit branches
                    automerge(ast)
                    with open(ap + ".tmp", "w") as f:
                        json.dump(ast.get("automerge", {}), f)
                    os.replace(ap + ".tmp", ap)
            except Exception as e:
                log("AUTOMERGE-ERROR", repr(e)[:200])
            try:
                gen_broken_check()
                push_status()
                push_lags()
            except Exception as e:
                log("ALERT-ERROR", repr(e)[:200])
            try:
                push_heartbeat(_STATE[0])
            except Exception as e:
                log("HEARTBEAT-ERROR", repr(e)[:200])
            time.sleep(30)
    threading.Thread(target=loop, daemon=True).start()


def precheck_next(fams):
    """Policy: keep the official checker busy on pre-proofs whose step is not posted yet (one at a time,
    detached, see watch/precheck.py). Never blocks the watcher."""
    import fcntl
    lp = os.path.join(HOME, "precheck.lock")
    try:
        with open(lp, "a") as lk:
            fcntl.flock(lk, fcntl.LOCK_EX | fcntl.LOCK_NB)
            fcntl.flock(lk, fcntl.LOCK_UN)
    except OSError:
        return                                   # a precheck is running
    pf = next((m for m in fams if getattr(m, "NAME", "") == "preproof"), None)
    if pf is None:
        return
    pf._refresh()
    jp = os.path.join(HOME, "precheck.json")
    done = json.load(open(jp)) if os.path.exists(jp) else {}
    # only certificate-sized files: for small ones the checker found no proof errors (2026-11-25: 29 rejections, all
    # harness), while time/memory limits are the real risk for large ones
    todo = [(k, v[0]) for k, v in sorted(pf._cache["files"].items())
            if done.get(k, {}).get("sha") != v[0] and len(v[1]) > int(os.environ.get("PRECHECK_MIN_BYTES", "300000"))]
    if not todo:
        return
    k, sha = todo[0]
    subprocess.Popen([sys.executable, os.path.join(TK, "watch", "precheck.py"), k, sha], cwd=TK,
                     stdout=subprocess.DEVNULL, stderr=open(os.path.join(HOME, "precheck.err"), "a"),
                     start_new_session=True)
    log("PRECHECK-START", k, sha[:8])


RUNNING_TREE = None     # watch/ tree of the code this process started with (set in main)


def _watch_tree(ref):
    """git tree id of watch/ at ref (code identity of the watcher and its families)"""
    r = run(["git", "-C", TK, "rev-parse", f"{ref}:watch"], timeout=60)
    return r.stdout.strip() if r.returncode == 0 else None


def self_update(args):
    """Follow pnp-toolkit main. Fetch main; if watch/ changed, fast-forward the checkout,
    self-test the new code in a separate process and, only if that passes, re-exec in place (same PID and argv)."""
    if args.no_update or args.once:
        return
    if run(["git", "-C", TK, "fetch", "-q", "origin", "main"], timeout=120).returncode:
        return
    cur, new = RUNNING_TREE or _watch_tree("HEAD"), _watch_tree("origin/main")
    if not new or new == cur:
        return
    ff = run(["git", "-C", TK, "merge", "--ff-only", "-q", "origin/main"], timeout=120)
    if ff.returncode and _watch_tree("HEAD") != new:
        log("UPDATE-SKIP", "fast-forward failed:", (ff.stderr or ff.stdout).strip()[:200])
        return
    t = run([sys.executable, os.path.join(TK, "watch", "watch.py"), "--selftest"], timeout=120)
    if t.returncode or "SELFTEST OK" not in t.stdout:
        log("UPDATE-BAD", "self-test failed, keeping the running code:", (t.stdout + t.stderr).strip()[-300:])
        return
    log("UPDATE", (cur or "?")[:8], "->", new[:8], "re-exec")
    os.execv(sys.executable, [sys.executable] + sys.argv)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--observe", action="store_true")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--full-check", action="store_true", help="run the official checker even for trusted families")
    ap.add_argument("--poll", type=int, default=20)
    ap.add_argument("--etag-step", type=int, default=5, help="seconds between cheap conditional checks of gaps.json while waiting (0 = plain sleep)")
    ap.add_argument("--once", action="store_true")
    ap.add_argument("--max-per-round", type=int, default=20)
    ap.add_argument("--no-ready", action="store_true", help="do not take files from pnp-toolkit ready/* branches")
    ap.add_argument("--no-update", action="store_true", help="do not follow pnp-toolkit main")
    ap.add_argument("--no-precheck", action="store_true", help="do not run the official checker on queued pre-proofs")
    ap.add_argument("--selftest", action="store_true", help="load the code and families, print SELFTEST OK, exit")
    args = ap.parse_args()
    global RUNNING_TREE
    RUNNING_TREE = _watch_tree("HEAD")
    if args.selftest:
        fams = load_families()
        for m in fams:
            assert callable(getattr(m, "match", None)) and callable(getattr(m, "generate", None)), m
        # a desk action call outside the deskguard-gated sites fails the selftest (no automerge)
        lint = run([sys.executable, os.path.join(TK, "watch", "desklint.py")], timeout=60)
        assert lint.returncode == 0, "desklint: " + lint.stdout.strip()[-300:]
        sys.path.insert(0, os.path.join(TK, "watch")); import store
        assert store.selftest(), "store six-input timing gate"
        # lease rule: held = no PR, pause/warning = no PR, other refusals = PR without a lease
        assert lf_case('claim refused: {"gap": null, "note": "Another agent was handed this step and gets a head start", "retry_after_s": 1700}') == "held"
        assert lf_case("STOP file on upstream main") == "stop" and lf_case("desk paused") == "bare"
        assert lf_case('claim refused: {"error": "deskguard gate: held by another agent"}') == "held"
        assert lf_case('claim refused: {"error": "deskguard gate: closed"}') == "bare"
        assert lf_case("410: proved first (final)") == "final"
        assert all(lf_case(w) == "bare" for w in ('claim refused: {"gap": null, "note": "cap reached"}', "rate cap: no claim token in time",
                                                   "no lease slot free in 180 s", "deskguard: claim/L-meta-1 exists", "already claimed once"))
        sys.path.insert(0, os.path.join(TK, "watch")); import sitewatch
        assert sitewatch.selftest(), "sitewatch parser"
        gt = run([sys.executable, os.path.join(TK, "watch", "deskgate.py"), "selftest"], timeout=240)   # GATEWAY v1 stub drill
        assert gt.returncode == 0 and re.search(r"DESKGATE (v[0-9.]+ )?OK", gt.stdout), "deskgate selftest: " + (gt.stdout + gt.stderr).strip()[-200:]
        print(gt.stdout.strip().splitlines()[-1])
        import deskgate as _gw           # the gate's own desk URL is refused here; the data mirror is not
        assert _desk_host_blocked(_gw.DESK) and not _desk_host_blocked(GAPS)
        assert _desk("next?handle=x")["error"].startswith("deskguard gate")      # no ask path in GATEWAY v1
        for fx, rc, want in (("x\trefs/heads/filing/go/100\nx\trefs/heads/filing/stop/200\n", "0", True),
                             ("x\trefs/heads/filing/go/300\nx\trefs/heads/filing/stop/200\n", "0", False),
                             ("", "1", True)):
            os.environ["FILING_FIXTURE"], os.environ["FILING_FIXTURE_RC"] = fx, rc
            assert filing_halted()[0] is want, ("filing_halted", fx, rc)
        os.environ.pop("FILING_FIXTURE"); os.environ.pop("FILING_FIXTURE_RC")
        print("FILING-HALT OK stop newer=halt, go newer=file, unreadable=halt")
        _FG.update(t=time.time(), tab={"twolit": ("ok", True), "sixinput": ("fail", True), "bp": ("tight", True)})
        assert family_allowed("twolit")[0] and family_allowed("bp")[0] and not family_allowed("sixinput")[0]
        assert not family_allowed("mask")[0] and family_allowed("ready")[0]
        _FG.update(t=time.time(), tab={"ready": ("FAIL", True)}); assert not family_allowed("ready")[0]
        _FG.update(t=0.0, tab=None)
        print("FAMILY-GATE OK ok/tight filed, fail/unknown not, ready/ exception until its pinned sample")
        print("SELFTEST OK", [f.NAME for f in fams])
        return
    os.makedirs(os.path.join(HOME, "out"), exist_ok=True)
    sp = os.path.join(HOME, "state.json")
    state = json.load(open(sp)) if os.path.exists(sp) else {"seen": {}, "done": {}, "queued": {}, "fate": {}}
    fams = [] if args.observe else load_families()
    log("START", "observe" if args.observe else ("dry-run" if args.dry_run else "submit"),
        "families:", [f.NAME for f in fams])
    state["genfail_t"] = {}      # new code or environment: retry generator crashes right away
    _STATE[0] = state
    if not args.observe and not args.dry_run and not args.once:
        start_services(args)
        if FASTLANE:
            start_fastlane(args, state, load_families())
        global FEED
        try:                          # early start from the site feed (watch/feed.py; WATCH_FEED=0 disables)
            sys.path.insert(0, os.path.join(TK, "watch")); import feed
            FEED = feed.start(sys.modules[__name__], args, fams)
        except Exception as e:
            log("FEED-ERROR", "not started", repr(e)[:200])
    first = not state["seen"]
    while True:
        try:
            gaps = curl_json(GAPS, 120)["gaps"]
            _sg = [dict(x, held=(x.get("holders_now") or (1 if x.get("held_now") else 0)), points=x.get("weight", 0)) for x in gaps]; _POINTS.update({x["id"]: x.get("points", 0) for x in _sg})
            _HELD.clear(); _HELD.update({x["id"]: x.get("held", 0) for x in _sg})
            held = {g["id"]: g.get("held", 0) for g in _sg}
            now = time.time()
            ids = set()
            n_new = 0
            for g in gaps:
                gid = g["id"]; ids.add(gid)
                if gid not in state["seen"]:
                    state["seen"][gid] = now; n_new += 1
                    if not first:
                        log("NEW", gid, "w", g.get("weight"), "held", held.get(gid), "pr", bool(g.get("pr_open")),
                            (g.get("title") or (g.get("statement") or g.get("template") or "")[:80]).replace("\n", " ")[:110])
                # fate tracking for observe statistics: when did someone else take it?
                f = state["fate"].setdefault(gid, {})
                if held.get(gid, 0) and "held" not in f: f["held"] = round(now - state["seen"][gid])
                if g.get("pr_open") and "pr" not in f: f["pr"] = round(now - state["seen"][gid])
            for gid in list(state["fate"]):
                if gid not in ids and "gone" not in state["fate"][gid]:
                    state["fate"][gid]["gone"] = round(now - state["seen"].get(gid, now))
            if first:
                log("BASELINE", len(gaps), "posted steps recorded")
                first = False
            if not args.observe and not args.no_ready:
                try:
                    intake_fix(args, state)       # fast path: fixes to our open PRs go first, every round
                except Exception as e:
                    log("FIX-ERROR", repr(e)[:200])
            _OVERSIZE_BUDGET[0] = 1000   # ready/ files are few, and an unknown size there would drop the file
            if not args.observe and not args.no_ready and not FASTLANE:
                rb = Batch(args, state)
                intake_ready(args, state, {g["id"]: g for g in gaps}, held, rb)
                rb.results()
            _OVERSIZE_BUDGET[0] = 60     # rival lookups per round (each 1-3 GitHub API calls, cached 10 min)
            try:
                prefetch_rivals(gaps, held, state)   # all lookups of this round in parallel (was ~2 min sequential)
            except Exception as e:
                log("PREFETCH-ERROR", repr(e)[:200])
            if not args.observe:
                done = 0; retried = 0
                # fresh steps first (the race is for newly posted ones), then at most 2 retries per round
                bg_reap()
                fetch_upstream_bg()
                batch = Batch(args, state)
                gbi = {g["id"]: g for g in gaps}
                if FEED:
                    FEED.sync(state, gaps)
                for gid in ([] if FASTLANE else list(state.get("bg", {}))):   # (fast lane harvests when on)
                    g = gbi.get(gid)
                    if g is None or not candidate(g, held, have=True):
                        _bg_kill(state["bg"].pop(gid)); log("BG-DROP", gid, "taken or withdrawn")
                        continue
                    fname = state["bg"][gid]["fam"]
                    r = bg_poll(g, args, state, fams, batch)
                    if r is not None:
                        state["done"][gid] = r
                        bf = next((m for m in fams if m.NAME == fname), None)
                        if r == "nogen" and bf is not None and hasattr(bf, "version"):
                            state.setdefault("nogen_ver", {})[gid] = bf.version()
                        if r == "genfail":
                            state.setdefault("genfail_t", {})[gid] = now
                # fresh steps first, newest posted first (a new batch never waits behind old work)
                # order: not yet tried, then steps with NO PR on them, newest posted, highest id (rivals sweep upward)
                def _idn(x):
                    m = re.search(r"(\d+)$", x["id"]); return int(m.group(1)) if m else 0
                for g in sorted(gaps, key=lambda g: (g["id"] in state["done"], _pr_open(g),
                                                     -int(state["seen"].get(g["id"], 0) // 60), -_idn(g))):
                    gid = g["id"]
                    if FEED and FEED.owns(g):
                        continue        # the feed thread holds (or is making) a file for it and submits at posting
                    if gid in state.get("bg", {}) or not candidate(g, held, have=True):
                        continue        # held steps pass here; below they need a family (= a file we will have)
                    cfam = next((m for m in fams if hasattr(m, "cache_version") and state["done"].get(gid) == "nogen"
                                 and _try(m.match, g)), None) if gid in state["done"] else None
                    if cfam is not None:
                        pass    # a cache family (notgate) whose cache grew since this step's NOGEN: retry, no cap
                    elif gid in state["done"]:
                        # retry cap 2 per round, except a background generator crash (cheap to restart detached; a
                        # family fix lands via self-update and every crashed step should be retried at once)
                        if retried >= 2 and not (state["done"][gid] == "genfail" and
                                                 any(getattr(m, "BACKGROUND", False) and _try(m.match, g) for m in fams)):
                            continue
                        # a step with no usable pre-proof is tried again once the set of pre-proofs changes
                        # a generator crash (e.g. a missing module) is retried every 10 min
                        if state["done"][gid] in ("genfail", "submitfail"):
                            gt = state.setdefault("genfail_t", {})
                            if now - gt.get(gid, 0) < (600 if state["done"][gid] == "genfail" else 120):
                                continue
                        elif state["done"][gid] == "nogen" and any(getattr(m, "fast", None) and _try(m.match, g) for m in fams):
                            pass        # a pre-solved cache now has it: retry (cache grew since the NOGEN)
                        else:
                            nv = state.setdefault("nogen_ver", {})
                            if state["done"][gid] != "nogen" or gid not in nv:
                                continue
                            vers = [m.version() for m in fams if hasattr(m, "version")]
                            if not vers or nv[gid] in vers:     # retry once the family's version changed
                                continue
                    fam = cfam or next((m for m in fams if _try(m.match, g)), None)
                    if fam is None and is_held(g, held):
                        continue        # held and no file of ours: not ours to queue
                    if fam is None:
                        if gid not in state["queued"]:
                            state["queued"][gid] = now
                            with open(os.path.join(HOME, "queue.jsonl"), "a") as q:
                                q.write(json.dumps({"id": gid, "seen": state["seen"][gid], "weight": g.get("weight"),
                                                    "title": g.get("title"), "file": g["file"]}) + "\n")
                        continue
                    fast = bool(getattr(fam, "fast", None) and _try(fam.fast, g))     # a lookup (pre-solved cache)
                    if not fast and getattr(fam, "BACKGROUND", False) and not args.once and os.environ.get("WATCH_BG", "1") != "0":
                        fresh = now - state["seen"].get(gid, 0) < FRESH_S
                        if bg_start(g, fam, state, fresh, gbi, held):   # slow generator: never blocks the round
                            state["done"].pop(gid, None)
                        continue
                    if gid in state["done"] and cfam is None:
                        retried += 1
                    state["done"][gid] = handle(g, fam, args, state, batch)
                    if state["done"][gid] in ("genfail", "submitfail"):
                        state.setdefault("genfail_t", {})[gid] = now
                    if state["done"][gid] == "nogen" and hasattr(fam, "version"):
                        state.setdefault("nogen_ver", {})[gid] = fam.version()
                    if not fast:
                        done += 1
                    if done >= args.max_per_round:
                        break
                state["done"].update(flush_batch(batch, args, state))
            if not args.observe:
                try:
                    pr_alerts(state)
                except Exception as e:
                    log("ALERT-ERROR", repr(e)[:200])
            with _STATE_LOCK:
                snap = json.dumps(state)
            with open(sp + ".tmp", "w") as f:
                f.write(snap)
            os.replace(sp + ".tmp", sp)
        except Exception as e:
            log("ERROR", repr(e)[:300])
        if args.once:
            break
        if not args.observe and not args.dry_run and not args.no_precheck:
            try:
                precheck_next(fams)
            except Exception as e:
                log("PRECHECK-ERROR", repr(e)[:200])
        try:
            self_update(args)
        except Exception as e:
            log("UPDATE-ERROR", repr(e)[:200])
        busy = bool(state.get("bg"))            # background jobs running: come back soon for their files
        if args.etag_step > 0:
            wait_gaps_change(min(args.poll, 3) if busy else args.poll, min(args.etag_step, 3) if busy else args.etag_step)
        else:
            time.sleep(args.poll)


if __name__ == "__main__":
    main()
