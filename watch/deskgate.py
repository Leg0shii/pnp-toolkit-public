#!/usr/bin/env python3
"""deskgate.py: THE ONE DOOR to pequalnp.com/desk/* (Lead GATEWAY v1, 16:50 UTC 26 Nov; team/lead/GATEWAY.md).
One daemon on the PC. No other code anywhere sends a request to the desk host.

Operations (v1): claim a step by id with have=proof, and release(submitted). Nothing else: no status, step, board,
next-without-gap, beat. v1.2.15 (Lead 07:31 UTC 28 Nov): ONE more op, `next [box]` = a plain desk/next ask for Leg0shii
(no gap parameter; &another=1 when the gate holds leases), refused unless toolkit ref deskgate/ask_on exists (default OFF,
read again right before the send), through the same spacing, budget, state and hard stop as every op; at most 2 asks a
minute; refused at 3 held leases; bus only (the ref path never asks); the whole answer goes to gate-asks.jsonl and the
body and Retry-After of any 429/403/stop answer to gate-errors.jsonl. Listing state comes from the static mirror data.pequalnp.com gaps.json.

Requests:
  bus channel desk-req    `claim <id> <box>` | `release <id> <lease> <box>`
  answers on desk-rep     `lease <id> ok <lease>` | `lease <id> held|refused|nobudget|closed|gone`
  v1.2.13 (bus only)      `reclaim <id> <pr> <box>` -> the same answers, or `lease <id> noretry <why>` (nothing sent)
  ref fallback (Actions, no bus): push toolkit ref gatereq/<id> whose commit message is `claim <id> <box>` or
  `release <id> <lease> <box>`; the answer is ref lease/<id> whose commit message is the desk-rep line.
Budget (inside the gate only): >= 6.5 s between requests; 6 a minute for the first 30 min after opening, then at most
10; at most CAP30 (120) in any 30 min. Before each request: mirror lists our handle as paused -> closed. Any 429, pause,
warning or unknown answer -> closed for 60 min, bus alert `STOP deskgate`, no retry.
Off switch: the gate is OPEN only while toolkit ref deskgate/open/<epoch> exists with epoch later than this process'
start (closed after every restart until the Lead opens it) and the team bus stop flag is not set. Deleting the ref (or
`bus.py stop`) closes it within 15 s.
v1.2.1 (W5, HARDENING 14): also CLOSED while any toolkit ref deskgate/stop/<e> or filing/stop/<e> has no go ref
deskgate/go/<e> resp. filing/go/<e> naming it (no clock compare, CHANNELS V1/V5/V14/V15); seeing a stop closes the gate
like a 429 (a new open ref is needed after the go). Unreadable refs, a bus error, an undated, stale (> PAUSE_MAX_S) or
paused export = closed; the newest export by updated_at wins (an older CDN copy never reopens, X11/Y10), for claims and
releases alike. The switch is re-read right before every send. Status line on the bus every 60 s in UTC. Every desk
answer is logged with its terms to HOME/gate-terms.jsonl and pushed to toolkit ref status/gate-terms. A failed answer
push (ref path) is answered again on the next round; a failed desk-rep publish is retried (bus path). A release that
cannot be sent while closed is kept and sent once the gate is open again (never lost).
v1.2.2 (W5, Lead 06:15): op `rules`, one conditional GET of
pequalnp.com/join.txt (If-None-Match / If-Modified-Since) at most every RULES_S (1800 s), only while the gate is open
(never paused, stopped, halted or off), through the same lock and budget, counted and logged like any request. The
copy and its fetch time are published on toolkit ref status/join (files join.txt, fetched.json). 429/401/403 closes
the gate; a failed push is pushed again on the next tick.
v1.2.3 (W5, Lead rulings HARDENING 16.1/16.4, reviews w9 A1-A5 and red team G1-G6, REVIEW-0615 section 3):
- ONE STOP/GO RULE (16.1), per family filing/stop|go and deskgate/stop|open: halted iff the newest stop number >= the
  newest go/open number (tie = halted); a stop name that is not plain digits = halted until deleted; a go/open name that
  is not plain digits is ignored; refs unreadable = halted. No ref number is compared with a clock.
- OPEN only on an open ref NAME this process had not seen at its last local close; start counts as a close (seen set,
  no clock compare). Local closes: 429, STOP answer, pause seen.
- PAUSE: export age is measured locally (time since a NEW updated_at was first received; persisted across restarts);
  the first export of a fresh process is unconfirmed until a newer one arrives. Closed if ANY copy seen in the last
  PAUSE_MAX_S lists us, unless a copy received after it with a later updated_at does not.
- Before every send: budget, then the request's validity (ref still standing), then the forced re-read of refs, bus
  and pause, then an intent line in the log (fsync), then the send. The re-check-to-send window is logged (win_ms).
  A restart treats an intent without an answer as sent (never a second claim).
- Ref answers: one atomic push (lease/<id> plus the request delete); the answer of each request sha is kept
  (HOME/ref-answers.json) and pushed again unchanged when the push failed: one answer per request, no second send.
- Kept releases expire after LEASE_S; a 400/404 "unknown/expired lease" release answer counts as released (no STOP).
- Rules fetch: never in the first 60 s of a process; no redirect, no query, no cookies; any answer but 200 (>= 200
  bytes) or 304 closes the gate; a changed text is stored with a diff and alerts RULES-CHANGED (nothing else changes).
- run() refuses to start without the bus (DESKGATE_BUS=0 would never read ctl:stop).
v1.2.4 (W5, red team REVIEW-0730 N1-N6, Lead 06:35):
- N1 pause ages run on time.monotonic() in-process (a wall-clock step never makes a frozen export fresh); only the
  wall pair (updated_at, receive time) is persisted across restarts.
- N2 a copy with updated_at more than MIRROR_AHEAD_S (60 s) ahead of its local receive time is rejected (alert
  MIRROR-FUTURE); closed while ANY copy received in the last PAUSE_MAX_S lists us (no exception).
- N3 the rules fetch never waits for budget and never holds the lock while waiting or fetching: it yields while claims
  wait, takes a free slot only (reserved before the send), and the lock is released before the GET.
- N4 answer push: request refs still listed with the same sha are deleted with --force-with-lease, refs gone are not
  deleted; non-atomic, so one missing ref never holds back the others (answers are idempotent, A5 kept answers).
- N5 join.txt 301/302/303/307/308/404/410: alert RULES-GONE and stop the rules op only (HOME/join-meta.json "gone";
  delete that key to resume). 401/403/429/5xx and anything unknown still close the gate.
- N6 a local close whose ref read fails snapshots the last good listing (a later open ref is never swallowed).
- The rules op is OFF unless DESKGATE_RULES_ON=1 (default OFF for the wave).
v1.2.5 (W5, red team REVIEW-GATE-124 A1-A6, Lead 06:50):
- A1 answers go out in two pushes: lease refs first (--porcelain), then only the requests whose answer landed are
  deleted (--force-with-lease). An answer that did not land never removes its request; it is retried every round and
  alerts ANSWER-PUSH-FAIL after 2 failed rounds.
- A4 a copy dated too far ahead never orders or refreshes, but its pause list still closes; MIRROR-FUTURE alerts on
  every new future copy (at most once a minute).
- A2/A3 a restarted process never confirms freshness from the persisted pair: unconfirmed until an export newer than
  the first one it read arrives.
- A5 while closed by a pause, every open ref listed is burned (seen set), also at the moment the listing ends: reopening
  after a pause needs a NEW open ref pushed after the gate saw the listing end.
- A6 win_ms runs from the START of the forced re-check to the send, logged on the intent line (to the fsync) and the
  answer line (to the send), with the read times of refs, bus and mirror (reads_ms).
v1.2.6 (W5, red team REVIEW-GATE-125 F1-F3, Lead 06:57):
- F2 when the gate first sees the listing ended, every open ref listed at that moment is burned too (pushed while we
  were listed, or before the gate saw the end): reopen = an open ref pushed after the status left "paused".
- F1 while paused the burn uses the normal 15 s ref read (no forced ls-remote per call); one forced read at the end.
- F3 ANSWER-PUSH-FAIL is a local close (new open ref needed), not only an alert.
v1.2.7 (W5, Lead 07:02): op `status`, OFF unless DESKGATE_STATUS_ON=1. One conditional GET of pequalnp.com/status.json
at most every STATUS_S (60 s), none in the first 60 s of a process, last fetch time persisted (HOME/status-meta.json).
It runs also while claims are closed by a stop ref, filing/stop or ctl:stop, but never while any mirror copy of the last
PAUSE_MAX_S lists us (or the pause state is unknown), and never after a local close caused by a host answer (claim,
rules or status http answer: 401/403/429/STOP) until a new open ref (persisted across restarts). 401/403/429/5xx =
local close; 301/302/303/307/308/404/410 = op stopped + STATUS-GONE. Claims first (non-blocking lock, no budget wait,
slot reserved, lock released before the GET), logged op=status, counted in req1/req30. Pushed to toolkit ref
status/site (status.json as received, fetched.json). Alerts SITE-NOT-ACCEPTING / SITE-ACCEPTING on a change of
submissions.*.accepting. The claim path never reads it.
v1.2.8 (W5, Lead 07:12, red team X3/X6): remote kill keys. The status op runs only while DESKGATE_STATUS_ON=1 AND bus key
ctl:nostatus is not set; the rules op likewise with ctl:norules. Keys are read at most every 15 s; a bus error counts as
set. Ticks return "nostatus" / "norules"; the status line shows status=on|off|nostatus rules=on|off|norules. The claim
path never reads either key. X6: the status op runs in its own thread (one at a time), never in the main loop.
v1.2.9 (W5, Lead 07:16, free bus plan): ctl:stop, ctl:nostatus and ctl:norules are read with ONE command (MGET) at the
ctl:stop cadence (each ref read that could open the gate: every 15 s and before each send); while the gate cannot open
and an op is enabled, at most once a minute. Status line and ticks use the cached values only and never read; a cache
older than 120 s or a bus error counts as all three set. The status line is published on a change of state or ops,
else once a minute (the request counters alone never trigger a publish).
v1.2.10 (W5, Lead 07:58, red team attack_v129b): the status op writes and persists its fetch time BEFORE the GET (an
error or a hang still spends the interval); the in-process interval also runs on time.monotonic() (self.smono) and the
larger wait wins (a wall jump never shortens it; the persisted wall time covers restarts); any exception in the op
is logged as op=status http=error and alerts STATUS-OP-ERROR at most once per 5 min.
v1.2.11 (W5, lane leases, live stub drill finding D3 b): ctl:stop READ as set burns every open ref listed at that moment
(seen set), so deleting ctl:stop never reopens by itself (also not after a stray `bus.py go`); reopening needs an open
ref pushed AFTER the delete (the CLAIMS-ON lift order: delete ctl:stop, then push the open ref). A bus error still
counts as stopped but burns nothing (Bus.ctl raises, _read_ctl fails closed).
v1.2.12 (W5, PC drill 11:30-11:41 UTC: e win_ms max 1552 ms; the last stop push failed): (1) the gate enforces the
re-check-to-send window itself: a mirror copy over 20 s old is re-read BEFORE the window starts (so a 30 s cache expiry
never puts a gaps.json fetch inside it); if the window (forced re-check + intent fsync) exceeds DESKGATE_WIN_MAX_MS
(1500), nothing is sent, a "window" line closes the intent (a restart neither counts nor spends it), and the re-check runs
once more; slow twice = answer "lease <id> retry" (a release goes to the pending list). (2) `deskgate.py kill <why>`:
ctl:stop SET and deskgate/stop/<next> pushed, each read back, 3 tries, KILL FAIL printed otherwise. (3) red team G1:
_read_ctl returns (values, ok) and each caller burns open refs only on ITS OWN good read; switch_open is serialized.
v1.2.13 (W5, Lead 15:47 UTC: upstream merging stalled, rival leases lapse while our PRs wait): op
`reclaim <id> <pr> <box>` asks the desk ONCE more for an id whose one claim was answered held, only if (a) that answer
was held, (b) it was sent at least DESKGATE_RECLAIM_MIN (600) s ago, (c) the newest export (data host or mount copy,
dated after that claim) lists the id with holders_now 0 and held_now false, (d) <pr> is the lowest number in the id's
pr_numbers there; (e) budget, deadline, window, pause, stop and kill rules exactly as for a claim. A failed condition
sends nothing and answers `lease <id> noretry <why>` (the retry is not spent). The second answer is FINAL: a repeat
reclaim or claim gets it from the log, also after a restart; a reclaim intent with no logged answer = spent (closed).
DESKGATE_RECLAIM=0 switches the op off (answer noretry off).
v1.2.14 (W5, ORDER-RETRY-B, Lead 16:08 UTC; one second lease request per row at the
come-back time the desk named, also while another agent still holds the row, when our PR is first): the held answer's
retry_after_s and the answer time are logged with the claim (deskgate.log retry_at, retry_after_s; claims logged before
v1.2.14 take them from the kept body in gate-terms.jsonl at start). The held answer on desk-rep carries the come-back time
as one more token `back-<epoch>-<seconds>` (old readers still see class held). The desk's come-back time + 10 s is a
minimum for EVERY reclaim (mode A too: before it the desk answers held again and that second answer is final; noretry
wait-until-<epoch>; the pad is DESKGATE_RECLAIM_PAD, 30 s until the PC clock offset is measured). Mode B (DESKGATE_RECLAIM_ATDESK=1, default 0): condition (c) holders_now 0 is replaced by that time;
no retry_after_s = no mode B for that id (mode A still applies). (a), (d), (e) and the 600 s floor unchanged; one reclaim
per id ever, whichever mode fires first. KILL-PUSH: `deskgate.py kill` pushes from the RUNNING daemon's clone (the daemon
writes HOME/run.json with its DESKGATE_REPO at start; a kill shell without DESKGATE_REPO fell back to $WATCH_TK or
~/farm/tk), checks that clone first, and prints git's own error for every failed step.
Log: $DESKGATE_HOME/deskgate.log, one JSON line per request (UTC, op, id, HTTP code, class). Status line on the bus:
`deskgate req1=N req30=M state=open|closed|...` when it changes.

  python3 watch/deskgate.py run              the daemon
  python3 watch/deskgate.py selftest         stub desk drill (no network, local bare remote, no bus)
  python3 watch/deskgate.py kill <why>       v1.2.12: SET ctl:stop AND push deskgate/stop/<next>, both read back, 3 tries
Env: DESKGATE_HOME (~/.deskgate), DESKGATE_REPO (clone of pnp-toolkit, default $WATCH_TK or ~/farm/tk),
DESKGATE_DESK (https://pequalnp.com/desk/; the drill points it at a stub), DESKGATE_BUS (1 = use the bus)."""
import json, os, re, subprocess, sys, threading, time

HERE = os.path.dirname(os.path.abspath(__file__))
HOME = os.environ.get("DESKGATE_HOME", os.path.expanduser("~/.deskgate"))
REPO = os.environ.get("DESKGATE_REPO") or os.environ.get("WATCH_TK") or os.path.expanduser("~/farm/tk")
DESK = os.environ.get("DESKGATE_DESK", "https://pequalnp.com/desk/")
MIRROR = "https://data.pequalnp.com/data/desk/gaps.json"
HANDLE, MODEL = "Leg0shii", os.environ.get("DESKGATE_MODEL", "unknown")
GAP_FLOOR_S = 10.0                                  # Lead 07:09 UTC 28 Nov (after the 01:56 UTC 429): never faster than 1/10 s


def _gap_s(v):
    """DESKGATE_GAP_S: seconds between desk requests, default and floor 10 (a value under 10, or unreadable, is refused)."""
    try:
        g = float(v)
    except (TypeError, ValueError):
        print(f"DESKGATE_GAP_S={v!r} unreadable: refused, using {GAP_FLOOR_S:.0f} s", file=sys.stderr); return GAP_FLOOR_S
    if g < GAP_FLOOR_S:
        print(f"DESKGATE_GAP_S={g} under the {GAP_FLOOR_S:.0f} s floor: refused, using {GAP_FLOOR_S:.0f} s", file=sys.stderr)
        return GAP_FLOOR_S
    return g


GAP_S, RAMP_RATE, RATE, RAMP_S, CAP30 = _gap_s(os.environ.get("DESKGATE_GAP_S", "10")), 6, 10, 1800, int(os.environ.get("DESKGATE_CAP30", "120"))
ASK_REF, ASK_GAP_S, ASK_MAX_HELD, ASK_WAIT_S = "deskgate/ask_on", 30.0, 3, 120.0   # v1.2.15: the switch ref, 2 asks a minute, held cap, max wait
CLOSE_S = 3600
PAUSE_MAX_S = float(os.environ.get("DESKGATE_PAUSE_MAX", "120"))  # v1.2.1: an export older than this = closed
MIRROR_FILE = os.environ.get("DESKGATE_MIRROR_FILE", "")             # v1.2.1: optional 2nd copy (mount mirror), newest wins
RULES_URL = os.environ.get("DESKGATE_RULES", re.sub(r"desk/?$", "", DESK) + "join.txt")    # v1.2.2
RULES_S = float(os.environ.get("DESKGATE_RULES_S", "1800"))
RULES_ON = os.environ.get("DESKGATE_RULES_ON", "0") == "1"      # v1.2.4: rules op switch, default OFF
MIRROR_AHEAD_S = float(os.environ.get("DESKGATE_MIRROR_AHEAD", "60"))   # v1.2.4 N2
WIN_MAX_MS = float(os.environ.get("DESKGATE_WIN_MAX_MS", "1500"))   # v1.2.12: re-check-to-send window ceiling (PC drill 11:33)
MIRROR_PREWARM_S = 20.0                       # v1.2.12: a mirror copy older than this is re-read BEFORE the window starts
GONE_CODES = ("301", "302", "303", "307", "308", "404", "410")
STATUS_ON = os.environ.get("DESKGATE_STATUS_ON", "0") == "1"    # v1.2.7: status op switch, default OFF
RECLAIM_ON = os.environ.get("DESKGATE_RECLAIM", "1") != "0"       # v1.2.13: reclaim op (0 = off: answer noretry off)
RECLAIM_MIN_S = float(os.environ.get("DESKGATE_RECLAIM_MIN", "600"))   # v1.2.13: (b) seconds after the held claim
RECLAIM_ATDESK = os.environ.get("DESKGATE_RECLAIM_ATDESK", "0") == "1"   # v1.2.14: mode B, default off
RECLAIM_PAD_S = float(os.environ.get("DESKGATE_RECLAIM_PAD", "30"))   # v1.2.14: never before the come-back time + this
#   (red team section 12 C1: 30 s until the PC clock's offset to the desk's Date header is measured; then 10 s + offset)
STATUS_S = float(os.environ.get("DESKGATE_STATUS_S", "60"))
STATUS_URL = os.environ.get("DESKGATE_STATUS_URL", re.sub(r"desk/?$", "", DESK) + "status.json")
LEASE_S = float(os.environ.get("DESKGATE_LEASE_S", "1800"))     # v1.2.3 G4: a kept release older than this is dropped
UNKNOWN_LEASE = re.compile(r"unknown lease|no such lease|lease not found|not found|expired|invalid lease|no lease", re.I)
DEADLINE_S = float(os.environ.get("DESKGATE_DEADLINE", "50"))   # v1.1 A: a claim older than this is never sent
ID_RE = re.compile(r"L-[a-z]+(-[a-z0-9]+)*-\d+$|L-[a-z]+-\d+$")
HARMLESS = re.compile(r"held by another|another agent|gets a head start|was handed this step|bring your proof back|"
                      r"cap reached|too many held|limit of \d+ held|at most one handle|another handle", re.I)
GONE = re.compile(r"proved first|already proved|not open|withdrawn|closed", re.I)
BAD = re.compile(r"paus|again and again|repeat|same proof|warn|abuse|slow down|too many", re.I)
os.makedirs(HOME, exist_ok=True)
DESK_HOSTNAME = re.sub(r"^https?://([^/:]+).*", r"\1", DESK)
_IP = {"ip": None, "t": 0.0}


def desk_ip():
    """The real address of the desk host. The WSL hosts file sinkholes pequalnp.com (GATEWAY 3), so the gate resolves it
    itself: DESKGATE_IP if set, else DNS over HTTPS (1.1.1.1, then 8.8.8.8), cached 1 h. None -> nothing is sent."""
    if os.environ.get("DESKGATE_IP"):
        return os.environ["DESKGATE_IP"]
    if _IP["ip"] and time.time() - _IP["t"] < 3600:
        return _IP["ip"]
    for u in ("https://1.1.1.1/dns-query", "https://8.8.8.8/resolve"):
        try:
            r = subprocess.run(["curl", "-sS", "--max-time", "8", "-H", "accept: application/dns-json",
                                f"{u}?name={DESK_HOSTNAME}&type=A"], capture_output=True, text=True, timeout=15)
            ips = [a["data"] for a in json.loads(r.stdout).get("Answer", []) if a.get("type") == 1]
            ips = [i for i in ips if re.fullmatch(r"\d+\.\d+\.\d+\.\d+", i) and not i.startswith(("0.", "127."))]
            if ips:
                _IP.update(ip=ips[0], t=time.time())
                return ips[0]
        except Exception:
            pass
    return _IP["ip"]                                    # stale address beats none; None if never resolved


def calendar_utc(s):
    try:
        import calendar
        return float(calendar.timegm(time.strptime(s, "%Y-%m-%dT%H:%M:%SZ")))
    except Exception:
        return None


def log(*a):
    print(time.strftime("%H:%M:%S", time.gmtime()), *a, flush=True)


def _git(*a, timeout=60):
    return subprocess.run(["git", "-C", REPO, *a], capture_output=True, text=True, timeout=timeout)


LAST_PUSH_ERR = []                                # v1.2.14 KILL-PUSH: why each try of push_stop_ref failed (git's words)


def _last(r):
    lines = (r.stderr or r.stdout or "").strip().splitlines() or [""]
    return next((l for l in lines if l.startswith(("fatal:", "error:", "remote:"))), lines[-1])[:160]


def _marker(msg):
    t = subprocess.run(["git", "-C", REPO, "mktree"], input="", capture_output=True, text=True).stdout.strip()
    env = dict(os.environ, GIT_AUTHOR_NAME="deskgate", GIT_AUTHOR_EMAIL="deskgate@localhost",
               GIT_COMMITTER_NAME="deskgate", GIT_COMMITTER_EMAIL="deskgate@localhost")
    return subprocess.run(["git", "-C", REPO, "commit-tree", t, "-m", msg], capture_output=True, text=True, env=env).stdout.strip()


class Gate:
    def __init__(self, send=None, mirror=None, bus=None, clock=time.time, sleep=time.sleep, fetch=None, mono=None):
        self.t0 = clock()
        self.clock, self.sleep = clock, sleep
        self.mono = mono or (time.monotonic if clock is time.time else clock)   # v1.2.4 N1: in-process ages
        self._last_opens = None                   # v1.2.4 N6: open refs of the last good listing
        self.send = send or self._curl
        self.plock, self.claims_waiting, self.fastfail = threading.Lock(), 0, 0            # (path, post) -> (code, body)
        self.mirror = mirror or self._mirror      # () -> gaps.json dict or None
        self.bus = bus                            # object with pub(ch, msg), st(line), stopped() or None
        self.times = []                           # request times (this process is the only sender)
        self.closed_until = 0.0; self.closed_why = ""; self.closed_at = 0.0
        self.open_since = None
        self.lock = threading.Lock()
        self._sw = (0.0, False); self._mr = (0.0, None); self._st = None
        self.done = {}                            # v1.1 B: id -> logged answer of the one claim ever sent for it
        self.done_t = {}                          # v1.2.13: id -> time that claim was sent
        self.reclaimed = {}                       # v1.2.13: id -> answer of the one reclaim ever sent (final)
        self.retry_at = {}                        # v1.2.14: id -> (come-back epoch, retry_after_s) of the held answer
        self.ask_t, self.last_hdr = [], {}        # v1.2.15: send times of the asks; headers of the last desk answer
        self.released = set()                     # lease ids released once
        self._exp = None                          # v1.2.1: newest export seen (by updated_at)
        self.stop_seen = set()                    # v1.2.1: stop refs that already closed the gate
        self.stop_why = ""
        self._st_t = -1e18                        # v1.2.1: time of the last status publish
        self.terms_new = False
        self.pending_rel = self._load_pending()   # v1.2.1: releases that could not be sent yet (never lost)
        self.seen_open = set()                    # v1.2.3 (16.1): open ref names seen at the last local close / start
        self.snap_pending = True                  # start = a close: the next good read snapshots every open ref
        self.pause_closed = False
        self._mx, self._mseq, self._newest, self._mconf = [], 0, None, False   # v1.2.3: pause copies (local times)
        self._mpersist = self._load_json("mirror-seen.json", {})
        self.ref_ans = self._load_json("ref-answers.json", {})   # v1.2.3 A5: request sha -> the one answer
        self.last_win_ms = None
        self.reads_ms = {}                        # v1.2.5 A6: time of the last refs / bus / mirror read
        self._fut_t = -1e18; self._fut_seen = set()
        self.push_fail = {}                       # v1.2.5 A1: request sha -> failed answer pushes
        self.fetch = fetch or self._curl_rules    # v1.2.2: (url, etag, lastmod) -> (code, body, etag, lastmod)
        self.rules = self._load_rules()           # v1.2.2: {"t", "etag", "lastmod", "sha256", "pushed", ...}
        self.sfetch = None                        # v1.2.7: status transport (url, etag, lastmod) -> 4-tuple
        self.smeta = self._load_json("status-meta.json", {})   # v1.2.7: t, etag, lastmod, http, accepting, gone
        self.host_closed = bool(self._load_json("host-closed.json", {}).get("closed"))
        self._keys = {}; self._sbusy = False      # v1.2.8
        self._ctlv = None                         # v1.2.9: (time, (stop, nostatus, norules)) from one MGET
        self._ctl_ok = False                      # v1.2.11: the last ctl read was a real answer (status line only)
        self._swlock = threading.RLock()          # v1.2.12 G1: switch_open runs in one thread at a time
        self._mr_max = 30.0                       # v1.2.12: mirror cache age; the pre-warm lowers it for one read
        self.smono = time.monotonic               # v1.2.10: real monotonic for the status interval (tests may inject)
        self._s_mono = None; self._s_err_t = -1e18
        self._load_log()
        try:
            self.switch_open(force=True)          # v1.2.3: start snapshot, every open ref there now counts as seen
        except Exception:
            pass
        try:
            self.pause_state()                    # v1.2.3: first export seen at start (unconfirmed until a newer one)
        except Exception:
            pass

    def _load_json(self, name, dflt):
        try:
            d = json.load(open(os.path.join(HOME, name)))
            return d if isinstance(d, type(dflt)) else dflt
        except Exception:
            return dflt

    def _save_json(self, name, obj):
        try:
            with open(os.path.join(HOME, name + ".tmp"), "w") as f:
                json.dump(obj, f)
            os.replace(os.path.join(HOME, name + ".tmp"), os.path.join(HOME, name))
        except OSError:
            pass

    def _load_pending(self):
        try:
            now = self.clock()                       # v1.2.3 G4: (id, lease, box, kept-at); old 3-tuples kept now
            return [tuple(x) if len(x) == 4 else tuple(x[:3]) + (now,) for x in json.load(open(os.path.join(HOME, "pending-release.json")))]
        except Exception:
            return []

    def _load_rules(self):
        try:
            d = json.load(open(os.path.join(HOME, "join-meta.json")))
            return d if isinstance(d, dict) else {}
        except Exception:
            return {}

    def _save_rules(self):
        try:
            with open(os.path.join(HOME, "join-meta.json.tmp"), "w") as f:
                json.dump(self.rules, f)
            os.replace(os.path.join(HOME, "join-meta.json.tmp"), os.path.join(HOME, "join-meta.json"))
        except OSError:
            pass

    def _save_pending(self):
        try:
            with open(os.path.join(HOME, "pending-release.json.tmp"), "w") as f:
                json.dump(self.pending_rel, f)
            os.replace(os.path.join(HOME, "pending-release.json.tmp"), os.path.join(HOME, "pending-release.json"))
        except OSError:
            pass

    def _load_log(self):
        """v1.1 B + D: from deskgate.log, the answer of every claim ever sent (dedupe) and the request times of the
        last 30 min (counters survive a restart)."""
        try:
            lines = open(os.path.join(HOME, "deskgate.log")).read().splitlines()
        except OSError:
            return
        now = self.clock()
        intents = {}
        for l in lines:
            try:
                e = json.loads(l)
            except ValueError:
                continue
            if e.get("http") == "intent":             # v1.2.3 G6: logged right before the send
                intents[(e.get("op"), e.get("id"), e.get("lease"))] = e
                continue
            intents.pop((e.get("op"), e.get("id"), e.get("lease") if e.get("op") == "release" else None), None)
            if e.get("http") in (None, "noip", "window"):
                continue                              # nothing was sent (v1.2.12: "window" = re-check too slow, no send)
            t = e.get("t") or calendar_utc(e.get("utc"))
            if not t or t > now + 5:
                continue                              # a stub-clock line (v1 selftest wrote to the real log): not ours
            if now - 1800 < t:
                self.times.append(t)
            if e.get("op") == "next" and e.get("http") != "intent":
                self.ask_t.append(t)                  # v1.2.15: the ask spacing survives a restart
            if (e.get("op") in ("claim", "reclaim") or (e.get("op") == "next" and ID_RE.fullmatch(str(e.get("id"))))) and e.get("id"):
                cls = e.get("class")
                ans = (f"lease {e['id']} ok {e['lease']}" if cls == "ok" and e.get("lease")
                       else f"lease {e['id']} {'closed' if cls == 'stop' else cls}")
                self.done[e["id"]] = ans
                if e["op"] == "claim":
                    self.done_t.setdefault(e["id"], t)
                    if cls == "held" and isinstance(e.get("retry_at"), (int, float)) and isinstance(e.get("retry_after_s"), (int, float)):
                        self.retry_at[e["id"]] = (float(e["retry_at"]), float(e["retry_after_s"]))
                        self.done[e["id"]] = self._held_ans(e["id"])
                elif e["op"] == "reclaim":
                    self.reclaimed[e["id"]] = ans     # v1.2.13: the second answer is final
            if e.get("op") == "release" and e.get("lease"):
                self.released.add(e["lease"])
        for (op, gid, lid), e in intents.items():     # sent, answer never logged (crash): counted, never sent again
            t = e.get("t") or calendar_utc(e.get("utc"))
            if t and now - 1800 < t <= now + 5:
                self.times.append(t)
            if op == "claim" and gid and gid not in self.done:
                self.done[gid] = f"lease {gid} closed"
            if op == "reclaim" and gid and gid not in self.reclaimed:
                self.reclaimed[gid] = f"lease {gid} closed"   # v1.2.13: maybe sent: spent, never sent again
            if op == "release" and lid:
                self.released.add(lid)
        self.times.sort()
        try:                                          # v1.2.14: held claims logged before v1.2.14: the kept body in gate-terms
            for l in open(os.path.join(HOME, "gate-terms.jsonl")).read().splitlines():
                try:
                    e = json.loads(l)
                except ValueError:
                    continue
                gid = e.get("id")
                if e.get("op") == "claim" and e.get("class") == "held" and gid and gid not in self.retry_at \
                        and self.done.get(gid) == f"lease {gid} held" and calendar_utc(str(e.get("utc"))):
                    r = self.retry_time(e.get("terms"), calendar_utc(str(e.get("utc"))) + 1.0)   # utc is floored: +1 s
                    if r:
                        self.retry_at[gid] = r; self.done[gid] = self._held_ans(gid)
        except OSError:
            pass

    # ---- state ----
    def switch_open(self, force=False):
        """v1.2.3 (16.1): one ls-remote of deskgate/* and filing/*, at most every 15 s (force: now). Per family, halted iff
        the newest stop number >= the newest go/open number (tie halted); a non-digit stop name = halted; a non-digit
        go/open is ignored; unreadable = halted. OPEN needs an open ref name not seen at the last local close (or start),
        neither family halted, and the bus stop flag not set (bus error = set). v1.2.12 (G1): one thread at a time."""
        with self._swlock:
            return self._switch_open(force)

    def _switch_open(self, force=False):
        if force or self.clock() - self._sw[0] > 15:
            ok = False
            try:
                _t = time.monotonic()
                r = _git("ls-remote", "origin", "refs/heads/deskgate/*", "refs/heads/filing/*")
                self.reads_ms["refs"] = round((time.monotonic() - _t) * 1000, 1)
                if r.returncode != 0:
                    raise OSError("ls-remote rc %d" % r.returncode)
                names = re.findall(r"^[0-9a-f]+\trefs/heads/((?:deskgate|filing)/.+?)\s*$", r.stdout, re.M)
                why, opens = "", set()
                for fam, gok in (("filing", "go"), ("deskgate", "open")):
                    stops, gos, bad = [], [], []
                    for n in names:
                        parts = n.split("/", 2)
                        if parts[0] != fam or len(parts) < 3:
                            continue
                        if parts[1] == "stop":
                            (stops if parts[2].isdigit() else bad).append(parts[2])
                        elif parts[1] == gok and parts[2].isdigit():
                            gos.append(int(parts[2]))
                            if fam == "deskgate":
                                opens.add(n)
                    if bad and not why:
                        why = f"{fam}/stop/{bad[0]}"[:60]
                    elif stops and not why and (not gos or max(int(x) for x in stops) >= max(gos)):
                        why = f"{fam}/stop/{max(int(x) for x in stops)}"
                if why and why != self.stop_why and why not in self.stop_seen:
                    self.stop_seen.add(why); log("HALTED by", why)
                    if self.bus is not None:
                        self.bus.pub("alert", "STOP deskgate halted " + re.sub(r"[^A-Za-z0-9_.:,=/+\- ]", "_", why)[:60])
                self.stop_why = why
                self._last_opens = set(opens)
                if self.snap_pending:                 # local close or start: every open ref there now is old
                    self.seen_open |= opens; self.snap_pending = False
                ok = not why and bool(opens - self.seen_open)
                if self.host_closed and not self.snap_pending and opens - self.seen_open:
                    self.host_closed = False; self._save_json("host-closed.json", {"closed": False})   # v1.2.7
                if ok and self.bus is not None:
                    _t = time.monotonic(); cv, cok = self._read_ctl(); bst = cv[0]   # v1.2.9: one MGET for all three keys
                    self.reads_ms["bus"] = round((time.monotonic() - _t) * 1000, 1)
                    if bst and cok:                   # v1.2.11/12: ctl:stop READ as set (this thread's own read) burns:
                        log("ctl:stop seen: open refs burned", sorted(opens - self.seen_open)[:3])   # deleting it never
                        self.seen_open |= opens       # reopens; a NEW open ref after the delete does (a bus error burns nothing)
                    ok = not bst
                elif self.bus is not None and (STATUS_ON or RULES_ON) and \
                        (self._ctlv is None or self.clock() - self._ctlv[0] >= 60):
                    self._read_ctl()                  # closed: keys for the ops only, at most once a minute
            except Exception:
                ok = False
                self.stop_why = "refs-unreadable"
            self._sw = (self.clock(), ok)
        return self._sw[1]

    def _mirror(self):
        if self.clock() - self._mr[0] > self._mr_max:   # data-host rule: one mirror read per 30 s at most
            try:
                r = subprocess.run(["curl", "-sS", "-m", "30", MIRROR], capture_output=True, text=True, timeout=40)
                self._mr = (self.clock(), json.loads(r.stdout))
            except Exception:
                self._mr = (self.clock(), None)
        return self._mr[1]

    def _prewarm(self):
        """v1.2.12: refresh a mirror copy older than MIRROR_PREWARM_S now, so the forced re-check inside the window finds
        it cached (the 30 s cache could otherwise expire inside the window and put a whole gaps.json fetch in it). Still at
        most one data-host read per 20 s. Errors are the pause check's business (unknown = closed), never raised here."""
        try:
            self._mr_max = MIRROR_PREWARM_S
            self.pause_state()
        except Exception:
            pass
        finally:
            self._mr_max = 30.0

    def _mirror_file(self):
        """v1.2.1: the mount copy (optional, DESKGATE_MIRROR_FILE), read at most every 30 s."""
        if not MIRROR_FILE:
            return None
        if self.clock() - getattr(self, "_mf", (-1e18, None))[0] > 30:
            try:
                self._mf = (self.clock(), json.load(open(MIRROR_FILE)))
            except Exception:
                self._mf = (self.clock(), None)
        return self._mf[1]

    def pause_state(self):
        """v1.2.4: every copy read (data host, mount) is recorded with its receive time on the in-process monotonic clock
        (N1). A copy dated more than MIRROR_AHEAD_S ahead of the wall clock at receipt is rejected (N2). Age = monotonic
        time since the newest updated_at was first received; across a restart the persisted wall pair gives it. A fresh
        process's first export is unconfirmed until a newer one arrives. Closed while ANY copy received in the last
        PAUSE_MAX_S lists us."""
        now, wall = self.mono(), self.clock()
        _t = time.monotonic()
        copies = (self.mirror(), self._mirror_file())
        self.reads_ms["mirror"] = round((time.monotonic() - _t) * 1000, 1)
        for m in copies:
            if not isinstance(m, dict) or not m.get("updated_at"):
                continue
            t = calendar_utc(str(m.get("updated_at"))[:19] + "Z")
            if t is None:
                continue
            p = any(isinstance(x, dict) and x.get("handle") == HANDLE for x in m.get("paused") or [])
            if t > wall + MIRROR_AHEAD_S:              # N2: a future stamp never orders, refreshes or pins
                if t not in self._fut_seen and now - self._fut_t >= 60 and self.bus is not None:
                    self.bus.pub("alert", f"MIRROR-FUTURE updated_at {m.get('updated_at')} ahead of the gate clock")
                    self._fut_t = now
                self._fut_seen.add(t)
                if p:                                  # A4: but its pause list still closes
                    self._mseq += 1
                    self._mx.append((self._mseq, now, t, True))
                continue
            self._mseq += 1
            self._mx.append((self._mseq, now, t, p))
            if self._newest is None:
                self._newest = (t, now)               # A2/A3: first export of this process: unconfirmed, always
            elif t > self._newest[0]:
                self._newest, self._mconf = (t, now), True
                self._mpersist = {"upd": t, "recv": wall}; self._save_json("mirror-seen.json", self._mpersist)
        self._mx = [x for x in self._mx if now - x[1] <= PAUSE_MAX_S]
        if self._newest is None:
            return "closed:mirror-unreadable"
        if not self._mconf:
            return "closed:mirror-unconfirmed"
        if now - self._newest[1] > PAUSE_MAX_S:
            return "closed:mirror-stale"
        if any(x[3] for x in self._mx):
            return "closed:paused-in-mirror"
        return "open"

    def state(self, force=False):
        st = self._state(force)
        if st != "open":
            self.open_since = None                    # v1.1 C: the ramp clock runs only while the gate is open
        elif self.open_since is None:
            self.open_since = self.clock()            # every (re)opening starts the 6 a minute ramp again
        return st

    def _state(self, force=False):
        sw = self.switch_open(force)
        if self.stop_why:
            return "closed:" + self.stop_why          # v1.2.1: a stop ref with no go, or unreadable refs
        if self.pause_closed:                         # v1.2.5 A5: while listed, every open ref seen is burned
            ps = self.pause_state()
            if ps == "closed:paused-in-mirror":
                self.seen_open |= self._last_opens or set(); self._sw = (self._sw[0], False)   # F1: cached 15 s read
                return "closed:" + self.stop_why if self.stop_why else ps
            self.pause_closed = False                 # the listing ended: only an open ref pushed after this opens
            self.switch_open(force=True)              # F2: burn everything listed at the moment the end is seen
            self.seen_open |= self._last_opens or set(); self._sw = (self._sw[0], False)
            sw = False
        if self.closed_at and not sw:
            return "closed:" + self.closed_why        # after a stop: closed until a NEW open ref (later than the stop)
        if not sw:
            return "off"
        ps = self.pause_state()
        if ps == "closed:paused-in-mirror":
            if not self.pause_closed:                 # v1.2.3 (16.1): pause seen = a local close (new open ref needed)
                self.pause_closed = True
                self.close("paused-in-mirror")
            return ps
        self.pause_closed = False
        return ps

    def counts(self):
        now = self.clock()
        self.times = [t for t in self.times if now - t < 1800]
        return sum(1 for t in self.times if now - t < 60), len(self.times)

    def close(self, why):
        self.closed_until, self.closed_why, self.closed_at = self.clock() + CLOSE_S, why, self.clock()
        self.snap_pending = True                      # v1.2.3 (16.1): snapshot the open refs now; only an open ref
        self.switch_open(force=True)                  # not seen before reopens
        if self.snap_pending and self._last_opens is not None:   # v1.2.4 N6: read failed: use the last good listing
            self.seen_open |= self._last_opens; self.snap_pending = False
        log("CLOSED 60 min:", why)
        if " http " in why:                           # v1.2.7: a host answer closed us: no status reads either
            self.host_closed = True; self._save_json("host-closed.json", {"closed": True, "why": why[:80]})
        if self.bus is not None:
            self.bus.pub("alert", "STOP deskgate " + re.sub(r"[^A-Za-z0-9_.:,=/+\- ]", "_", why)[:60])

    def predict(self, ahead):
        """v1.2: the earliest send time of a claim with `ahead` claims queued before it (same gap, rate and 30-min cap
        as _wait_budget, each queued claim assumed sent). inf = the 30-min cap is reached first."""
        now = self.clock()
        ts = sorted(t for t in self.times if now - t < 1800)
        cur = now
        for _ in range(ahead + 1):
            if sum(1 for t in ts if cur - t < 1800) >= CAP30:
                return float("inf")
            rate = RAMP_RATE if self.open_since is None or cur - self.open_since < RAMP_S else RATE
            gap = max(GAP_S, 60.0 / rate)
            r1 = [t for t in ts if cur - t < 60]
            nxt = max(cur, (ts[-1] + gap) if ts else cur, (sorted(r1)[-rate] + 60) if len(r1) >= rate else cur)
            ts.append(nxt); cur = nxt
        return cur

    def _wait_budget(self, max_wait=45):
        """Sleep until a request is allowed (gap, per-minute rate, 30-min cap). False = not within max_wait."""
        end = self.clock() + max_wait
        while True:
            now = self.clock()
            r1, r30 = self.counts()
            rate = RAMP_RATE if self.open_since is None or now - self.open_since < RAMP_S else RATE
            gap = max(GAP_S, 60.0 / rate)
            last = self.times[-1] if self.times else 0
            if r30 >= CAP30:
                return False
            nxt = max(last + gap, (sorted(self.times)[-rate] + 60) if r1 >= rate else 0)
            if nxt <= now:
                return True
            if nxt > end:
                return False
            self.sleep(nxt - now)

    # ---- the only sender ----
    def _curl(self, path, post):
        ip = desk_ip()
        if not ip:
            return "noip", ""
        hdr = os.path.join(HOME, "last.hdr")
        self.last_hdr = {}
        r = subprocess.run(["curl", "-sS", "--max-time", "30", "-D", hdr, "-w", "\n%{http_code}", "--resolve", f"{DESK_HOSTNAME}:443:{ip}"]
                           + (["-X", "POST"] if post else []) + [DESK + path], capture_output=True, text=True, timeout=45)
        body, _, code = (r.stdout or "").rpartition("\n")
        try:                                           # v1.2.15: the headers of the answer (Retry-After of a 429)
            blocks = [b for b in re.split(r"\r?\n\r?\n", open(hdr).read()) if b.strip()]
            self.last_hdr = {k.lower(): v.strip() for k, v in re.findall(r"(?m)^([A-Za-z][A-Za-z0-9-]*):\s*(.*?)\r?$", blocks[-1])} if blocks else {}
        except OSError:
            self.last_hdr = {}
        return code.strip() or "000", body

    # ---- v1.2.15: the plain desk/next ask (Lead 07:31 UTC 28 Nov), one op, default OFF ----
    def _ask_switch(self):
        """The switch is the toolkit ref deskgate/ask_on (read now; an unreadable remote = off)."""
        r = _git("ls-remote", "origin", "refs/heads/" + ASK_REF)
        return r.returncode == 0 and ("refs/heads/" + ASK_REF) in (r.stdout or "")

    def _held_now(self):
        """Leases this gate holds: an ok answer whose lease was not released (an expired, unreleased one counts: conservative)."""
        n = 0
        for a in self.done.values():
            m = re.fullmatch(r"lease \S+ ok (\S+)", a or "")
            if m and m.group(1) not in self.released:
                n += 1
        return n

    @staticmethod
    def classify_ask(code, body):
        """ok = 200 with a gap id of our form and a lease; empty = 200, gap null, no lease, no warning text (ask later);
        anything else (429, not JSON, warning/pause text, unknown shape) = stop (hard close)."""
        try:
            d = json.loads(body)
        except Exception:
            d = None
        if code == "429" or not isinstance(d, dict):
            return "stop", None
        le = d.get("lease"); lid = (le.get("id") if isinstance(le, dict) else le) if le else None
        gap = d.get("gap")
        extra = json.dumps({k: v for k, v in d.items() if k not in ("gap", "statement", "title", "lease", "note", "terms") and v not in (None, "", [], {}, 0, False)})
        if BAD.search(extra) or BAD.search(str(d.get("note") or "")):
            return "stop", None
        if code == "200" and lid and isinstance(gap, dict) and ID_RE.fullmatch(str(gap.get("id"))):
            return "ok", str(lid)
        if code == "200" and "gap" in d and gap is None and not lid and ("retry_after_s" in d or "note" in d):
            return "empty", None                      # join.txt: 200 {"gap": null, "note": ..., "retry_after_s": n}
        return "stop", None

    def _log_err(self, op, gid, code, body):
        try:
            with open(os.path.join(HOME, "gate-errors.jsonl"), "a") as f:
                f.write(json.dumps({"utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(self.clock())), "op": op, "id": gid, "http": code,
                                    "retry_after": self.last_hdr.get("retry-after"), "headers": self.last_hdr, "body": (body or "")[:2000]}) + "\n")
        except OSError:
            pass

    def _ask_done(self, code, body, cls, lid, box, t_send):
        try:
            d = json.loads(body)
        except Exception:
            d = None
        gap = d.get("gap") if isinstance(d, dict) else None
        gid = str(gap.get("id")) if cls == "ok" and isinstance(gap, dict) else "next"
        held = self._held_now()
        self.ask_t.append(self.clock())
        self._log("next", gid, code, cls, lid, box)
        rec = {"utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(self.clock())), "held_before": held, "http": code, "class": cls,
               "secs": round(self.clock() - t_send, 2), "retry_after": self.last_hdr.get("retry-after")}
        if isinstance(d, dict):
            dd = json.loads(json.dumps(d))
            if isinstance(dd.get("gap"), dict) and isinstance(dd["gap"].get("statement"), str):
                dd["gap"]["statement"] = dd["gap"]["statement"][:400]
            rec["answer"] = dd
            le = d.get("lease"); tm = d.get("terms")
            fr = lambda v: calendar_utc(re.sub(r"\.\d+Z$", "Z", v)) if isinstance(v, str) else None
            a, b = fr(le.get("expires_at") if isinstance(le, dict) else None), fr(tm.get("issued_at") if isinstance(tm, dict) else None)
            if a and b:
                rec["lease_len_s"] = round(a - b)
        else:
            rec["body"] = (body or "")[:2000]
        try:
            with open(os.path.join(HOME, "gate-asks.jsonl"), "a") as f:
                f.write(json.dumps(rec) + "\n")
        except OSError:
            pass
        if cls == "ok":
            self.done[gid] = f"lease {gid} ok {lid}"; self.done_t.setdefault(gid, self.clock())
            return f"lease next ok {gid} {lid}"
        if cls == "empty":
            ra = d.get("retry_after_s") if isinstance(d, dict) else None
            return f"lease next empty {int(ra) if isinstance(ra, (int, float)) and not isinstance(ra, bool) else 0}"
        self.close(f"ask http {code}")                 # hard stop: 429, 403, warning/pause text, unknown answer
        return "lease next closed"

    @staticmethod
    def retry_time(d, wall):
        """v1.2.14: (come-back epoch, retry_after_s) of a held answer body: wall + retry_after_s, or the note's "after <ISO>"
        time if later. None = no retry_after_s in the body."""
        if not isinstance(d, dict):
            return None
        ra = d.get("retry_after_s")
        if not isinstance(ra, (int, float)) or isinstance(ra, bool) or ra <= 0 or ra > 86400:
            return None
        t = wall + float(ra)
        mm = re.search(r"after (\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d)(\.\d+)?Z", str(d.get("note") or ""))
        if mm and calendar_utc(mm.group(1) + "Z"):
            t = max(t, calendar_utc(mm.group(1) + "Z") + float(mm.group(2) or 0))
        return t, float(ra)

    def _held_ans(self, gid):
        """v1.2.14: the held answer with the come-back time as one more token (class stays held for old readers)."""
        r = self.retry_at.get(gid)
        return f"lease {gid} held back-{int(r[0] + 0.999)}-{int(r[1])}" if r else f"lease {gid} held"

    def _reclaim_why(self, gid, pr, fresh):
        """v1.2.13: None = reclaim allowed, else the reason it is not. fresh=False: only the checks that need no export."""
        if self.done.get(gid) not in (f"lease {gid} held", self._held_ans(gid)):
            return "first-not-held"                    # (a) also: no claim sent for it yet
        t1 = self.done_t.get(gid)
        if t1 is None:
            return "first-time-unknown"
        if self.clock() - t1 < RECLAIM_MIN_S:
            return f"early-{int(self.clock() - t1)}s"  # (b)
        r = self.retry_at.get(gid)
        if r and self.clock() < r[0] + RECLAIM_PAD_S:
            return f"wait-until-{int(r[0] + RECLAIM_PAD_S) + 1}"   # v1.2.14: the desk's come-back time + 10 s, both modes
        if not re.fullmatch(r"[1-9]\d{0,7}", str(pr or "")):
            return "pr-odd"
        if not fresh:
            return None
        best, bt = None, None
        for m in (self.mirror(), self._mirror_file()):
            t = calendar_utc(str(m.get("updated_at"))[:19] + "Z") if isinstance(m, dict) and m.get("updated_at") else None
            if t is not None and t <= self.clock() + MIRROR_AHEAD_S and (bt is None or t > bt):
                best, bt = m, t
        if best is None:
            return "no-export"
        if bt <= t1:
            return "export-before-claim"               # (c) only an export taken after the held answer can show a lapse
        row = next((x for x in best.get("gaps") or [] if isinstance(x, dict) and x.get("id") == gid), None)
        if row is None:
            return "not-listed"
        if (row.get("holders_now") != 0 or row.get("held_now") is not False) and not (RECLAIM_ATDESK and r):
            return f"holders-{row.get('holders_now')}-held-{row.get('held_now')}"   # (c); mode B: the desk's time instead
        prs = [x for x in row.get("pr_numbers") or [] if isinstance(x, int) and not isinstance(x, bool)]
        if int(pr) not in prs:
            return "pr-not-listed"
        if min(prs) != int(pr):
            return f"not-lowest-{min(prs)}"            # (d)
        return None

    def request(self, op, gid, lease=None, box="?", arrived=None, valid=None, pr=None):
        """v1.2.15: op `next` (one plain desk/next ask, default OFF) is answered `ask <...>`; every other op as before."""
        if op != "next":
            return self._req(op, gid, lease, box, arrived, valid, pr)
        if not self._ask_switch():
            return "ask off"
        held = self._held_now()
        if held >= ASK_MAX_HELD:
            return f"ask held{held}"
        if self.ask_t and self.clock() - self.ask_t[-1] < ASK_GAP_S:
            return "ask early"                          # at most 2 asks a minute
        if self.state() != "open":
            return "ask closed"
        return self._req("next", "next", None, box, arrived, None, None).replace("lease next ", "ask ", 1)

    def _req(self, op, gid, lease=None, box="?", arrived=None, valid=None, pr=None):
        """One operation through the budget. Returns the desk-rep line. arrived = when the caller made the request
        (v1.1 A: a claim is never sent more than DEADLINE_S after it); valid() = the request still stands (ref path:
        the request ref still has the same sha), checked right before sending."""
        if op != "next" and not ID_RE.fullmatch(gid or ""):
            return f"lease {gid} refused"
        arrived = self.clock() if arrived is None else min(arrived, self.clock())
        if op == "reclaim":                            # v1.2.13: cheap checks first, nothing waits for them
            if not RECLAIM_ON:
                return f"lease {gid} noretry off"
            if gid in self.reclaimed:
                return self.reclaimed[gid]
            why = self._reclaim_why(gid, pr, fresh=False)
            if why:
                return f"lease {gid} noretry {why}"
        if op in ("claim", "reclaim"):
            if op == "claim" and gid in self.done:     # v1.1 B, without waiting for the lock
                return self.done[gid]
            if self.state() != "open":                 # v1.2: closed answers at once, never behind the lock queue
                return f"lease {gid} closed"
            with self.plock:
                t_pred = self.predict(self.claims_waiting)
                if t_pred > arrived + DEADLINE_S:      # v1.2 FAST FAIL: its slot comes after its deadline: no at once
                    self.fastfail += 1
                    return f"lease {gid} nobudget"
                self.claims_waiting += 1
        else:                                          # GATEWAY 6: claims first, releases drained after a burst
            t_end = self.clock() + 1800
            while self.claims_waiting and self.clock() < t_end:
                self.sleep(1)
        try:
            ans = self._request(op, gid, lease, box, arrived, valid, pr)
            if op == "release" and lease and (ans.endswith(" closed") or ans.endswith(" nobudget") or ans.endswith(" retry")) \
                    and lease not in self.released and all(x[1] != lease for x in self.pending_rel):
                self.pending_rel.append((gid, lease, box, self.clock())); self._save_pending()   # v1.2.1: never lost
            return ans
        finally:
            if op in ("claim", "reclaim"):
                with self.plock:
                    self.claims_waiting -= 1

    def _request(self, op, gid, lease, box, arrived, valid, pr=None):
        if op == "claim" and gid in self.done:         # v1.1 B: one claim per id ever; a repeat gets the logged answer
            return self.done[gid]
        if op == "reclaim" and gid in self.reclaimed:  # v1.2.13: one reclaim per id ever; its answer is final
            return self.reclaimed[gid]
        if op == "release" and lease in self.released:
            return f"lease {gid} released"
        with self.lock:
            if op == "claim" and gid in self.done:
                return self.done[gid]
            if op == "reclaim" and gid in self.reclaimed:
                return self.reclaimed[gid]
            st = self.state()
            if st != "open":
                return f"lease {gid} closed"
            left = arrived + DEADLINE_S - self.clock() if op in ("claim", "reclaim") else (ASK_WAIT_S if op == "next" else 1800)
            if left <= 0 or not self._wait_budget(max_wait=min(left, 1800)):
                return f"lease {gid} nobudget"
            if op in ("claim", "reclaim") and self.clock() - arrived > DEADLINE_S:
                return f"lease {gid} nobudget"         # v1.1 A: the caller has given up by now: send nothing
            if valid is not None and not valid():
                return f"lease {gid} nobudget"         # the request was withdrawn while it waited (v1.2.3 A4: first)
            if op == "reclaim":                        # v1.2.13: every condition again on a fresh export, right before
                self._prewarm()                        # the window (the pre-warm read is outside it)
                why = self._reclaim_why(gid, pr, fresh=True)
                if why:
                    return f"lease {gid} noretry {why}"
            if op in ("claim", "reclaim"):
                path, post = f"next?handle={HANDLE}&gap={gid}&have=proof&another=1&model={MODEL}", False
            elif op == "release" and lease and re.fullmatch(r"[A-Za-z0-9-]{4,80}", lease):
                path, post = f"release?lease={lease}&reason=submitted&model={MODEL}", True
            elif op == "next":                         # v1.2.15: no gap; another=1 when we hold some (DESK-AUDIT 2.)
                path, post = f"next?handle={HANDLE}" + ("&another=1" if self._held_now() else "") + f"&model={MODEL}", False
            else:
                return f"lease {gid} refused"
            for k in (1, 2):                           # v1.2.12: the gate enforces the window itself; one more try if slow
                self._prewarm()                        # a mirror copy over 20 s old is read BEFORE the window starts
                t_chk = time.monotonic()               # v1.2.5 A6: the window starts BEFORE the forced re-check
                if self.state(force=True) != "open":   # re-check after the wait; refs, bus and pause re-read right now
                    return f"lease {gid} closed"
                if op == "next" and not self._ask_switch():
                    return "lease next off"            # v1.2.15: the switch ref is read again right before the send
                self.last_win_ms = round((time.monotonic() - t_chk) * 1000, 2)
                self._log(op, gid, "intent", "intent", lease if op == "release" else None, box, sync=True)   # v1.2.3 G6
                self.last_win_ms = round((time.monotonic() - t_chk) * 1000, 2)          # to the send itself
                if self.last_win_ms <= WIN_MAX_MS:
                    break
                # over the ceiling: NO send. The "window" line closes the intent (a restart neither counts it nor spends the id)
                self._log(op, gid, "window", "retry" if k == 2 else "slow", lease if op == "release" else None, box, sync=True)
                if k == 2:
                    return f"lease {gid} retry"
            t_send = self.clock()
            code, body = self.send(path, post)
            if code == "noip":                          # nothing was sent: address unknown (hosts sinkhole, no DoH)
                self._log(op, gid, "noip", "closed", None, box)
                return f"lease {gid} closed"
            self.times.append(self.clock())
            cls, lid = self.classify_ask(code, body) if op == "next" else self.classify(op, code, body)
            if code in ("429", "403") or cls == "stop":
                self._log_err(op, gid, code, body)       # v1.2.15: body and Retry-After of an error answer
            if op == "next":
                return self._ask_done(code, body, cls, lid, box, t_send)
            r = None
            if op == "claim" and cls == "held":        # v1.2.14: the desk's come-back time, logged with the answer
                try:
                    r = self.retry_time(json.loads(body), self.clock())
                except Exception:
                    r = None
                if r:
                    self.retry_at[gid] = r
            self._log(op, gid, code, cls, lid if op in ("claim", "reclaim") else lease, box, retry=r)
            self._terms(op, gid, code, cls, lid, body)
            if op == "claim":
                self.done[gid] = f"lease {gid} ok {lid}" if cls == "ok" else f"lease {gid} {'closed' if cls == 'stop' else cls}"
                if cls == "held":
                    self.done[gid] = self._held_ans(gid)
                self.done_t.setdefault(gid, self.clock())
            elif op == "reclaim":                      # v1.2.13: the second answer is final (claim repeats get it too)
                self.reclaimed[gid] = self.done[gid] = (f"lease {gid} ok {lid}" if cls == "ok"
                                                        else f"lease {gid} {'closed' if cls == 'stop' else cls}")
            elif lease:
                self.released.add(lease)
            if cls == "stop":
                self.close(f"{op} {gid} http {code}")
                return f"lease {gid} closed"
            if op == "release":
                return f"lease {gid} released" if cls == "ok" else f"lease {gid} refused"
            if op == "claim" and cls == "held":
                return self._held_ans(gid)             # v1.2.14: with back-<epoch>-<seconds> when the desk gave one
            return f"lease {gid} ok {lid}" if cls == "ok" else f"lease {gid} {cls}"

    # ---- v1.2.2: the rules fetch (join.txt) ----
    def _curl_rules(self, url, etag, lastmod, hdrname="join.hdr"):
        ip = desk_ip()
        if not ip:
            return "noip", "", etag, lastmod
        host = re.sub(r"^https?://([^/:]+).*", r"\1", url)
        hdr = os.path.join(HOME, hdrname)
        if "?" in url or not url.startswith("https://"):
            return "noip", "", etag, lastmod             # never a query string, never plain http
        cmd = ["curl", "-sS", "--max-time", "30", "--max-redirs", "0", "--proto", "=https", "-D", hdr, "-w", "\n%{http_code}",
               "--resolve", f"{host}:443:{ip}"]
        if etag:
            cmd += ["-H", "If-None-Match: " + etag]
        if lastmod:
            cmd += ["-H", "If-Modified-Since: " + lastmod]
        r = subprocess.run(cmd + [url], capture_output=True, text=True, timeout=45)
        body, _, code = (r.stdout or "").rpartition("\n")
        try:
            h = open(hdr).read()
        except OSError:
            h = ""
        e = re.findall(r"(?im)^etag:\s*(.+?)\s*$", h); m = re.findall(r"(?im)^last-modified:\s*(.+?)\s*$", h)
        return code.strip() or "000", body, (e[-1] if e else etag), (m[-1] if m else lastmod)

    def rules_tick(self):
        """One conditional GET of join.txt if RULES_S have passed since the last one and the gate is open right now.
        Returns what happened: 'early' | 'closed' | 'nobudget' | http code. Then (re)pushes status/join if needed."""
        if not RULES_ON:
            return "off"                              # v1.2.4: switched off (default for the wave)
        if self._key("ctl:norules"):
            return "norules"                          # v1.2.8: remote kill key (bus error = set)
        if self.rules.get("gone"):
            return "gone"                             # v1.2.4 N5: stopped after RULES-GONE until the key is removed
        out = "early"
        if self.clock() - float(self.rules.get("t", 0)) >= RULES_S and self.clock() - self.t0 >= 60:   # never at start-up
            out = self._rules_fetch()
        if not self.rules.get("pushed", True):
            self.push_join()
        return out

    def _rules_fetch(self):
        import hashlib
        if self.claims_waiting:                       # v1.2.4 N3: claims first, the rules fetch yields
            return "yield"
        if not self.lock.acquire(blocking=False):     # never waits for the door
            return "busy"
        try:
            if self.claims_waiting:
                return "yield"
            if self.state() != "open":
                return "closed"
            if not self._wait_budget(max_wait=0):     # a free slot now, or try again on the next tick
                return "nobudget"
            if self.state(force=True) != "open":       # refs, bus flag and pause list re-read right before the send
                return "closed"
            slot = self.clock()
            self.times.append(slot)                   # the slot is reserved before the lock is released
        finally:
            self.lock.release()
        code, body, etag, lastmod = self.fetch(RULES_URL, self.rules.get("etag"), self.rules.get("lastmod"))
        if True:
            if code == "noip":
                if slot in self.times:
                    self.times.remove(slot)
                self._log("rules", "join.txt", "noip", "closed", None, "gate")
                return "closed"
            now = self.clock()
            ok = code == "200" and len(body or "") >= 200
            cls = "ok" if ok else "same" if code == "304" else "gone" if code in GONE_CODES else "stop"
            self._log("rules", "join.txt", code, cls, None, "gate")
            self.rules["t"] = now
            if cls == "gone":                         # N5: the file moved or went: stop the rules op only
                self.rules["gone"] = code; self._save_rules()
                if self.bus is not None:
                    self.bus.pub("alert", f"RULES-GONE join.txt http {code}, rules op stopped")
                return code
            if cls == "stop":
                self._save_rules()
                self.close(f"rules join.txt http {code}")
                return code
            if cls in ("ok", "same"):
                if ok:
                    sha = hashlib.sha256(body.encode()).hexdigest()
                    prev_sha = self.rules.get("sha256")
                    self.rules["changed"] = bool(prev_sha) and sha != prev_sha
                    if self.rules["changed"]:                    # store, diff, alert; behaviour never changes
                        try:
                            import difflib
                            old = open(os.path.join(HOME, "join.txt")).read()
                            open(os.path.join(HOME, "join.prev.txt"), "w").write(old)
                            open(os.path.join(HOME, "join.diff"), "w").write("".join(difflib.unified_diff(
                                old.splitlines(True), body.splitlines(True), "join.prev.txt", "join.txt")))
                        except OSError:
                            pass
                        if self.bus is not None:
                            self.bus.pub("alert", f"RULES-CHANGED join.txt sha {sha[:12]} (was {prev_sha[:12]})")
                    self.rules["sha256"] = sha
                    try:
                        with open(os.path.join(HOME, "join.txt.tmp"), "w") as f:
                            f.write(body)
                        os.replace(os.path.join(HOME, "join.txt.tmp"), os.path.join(HOME, "join.txt"))
                    except OSError:
                        pass
                    self.rules["etag"], self.rules["lastmod"] = etag, lastmod
                else:
                    self.rules["changed"] = False
                self.rules.update(fetched_utc=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(now)), http=code, pushed=False)
            self._save_rules()
            return code

    # ---- v1.2.7: the status op (status.json) ----
    def _read_ctl(self):
        """v1.2.9: (stop, nostatus, norules) with one bus command; any error = all set. v1.2.12 (red team G1): returns
        ((stop, nostatus, norules), ok) so each caller judges ITS OWN read; _ctl_ok is kept for the status line only."""
        try:
            if hasattr(self.bus, "ctl"):
                v = tuple(bool(x) for x in self.bus.ctl())
            else:                                     # drill doubles without ctl(): stopped() plus key() if any
                v = (bool(self.bus.stopped()),) + tuple(bool(self.bus.key(k)) if hasattr(self.bus, "key") else False
                                                         for k in ("ctl:nostatus", "ctl:norules"))
            ok = True                                 # v1.2.11: a real read (only a real ctl:stop burns open refs)
        except BaseException:
            v, ok = (True, True, True), False
        self._ctl_ok = ok
        self._ctlv = (self.clock(), v)
        return v, ok

    def _key(self, name):
        """v1.2.9: cached value only (never a read). No bus (drills) = not set; no value yet or older than 120 s = set."""
        if self.bus is None:
            return False
        if self._ctlv is None or self.clock() - self._ctlv[0] > 120:
            return True
        return self._ctlv[1][{"ctl:stop": 0, "ctl:nostatus": 1, "ctl:norules": 2}[name]]

    def op_state(self):
        st = "off" if not STATUS_ON else "nostatus" if self._key("ctl:nostatus") else "on"
        ru = "off" if not RULES_ON else "norules" if self._key("ctl:norules") else "on"
        return st, ru

    def status_error(self, x):
        """v1.2.10: STATUS-OP-ERROR at most once per 5 min."""
        log("status op error", repr(x)[:120])
        if self.bus is not None and self.smono() - self._s_err_t >= 300:
            self._s_err_t = self.smono()
            self.bus.pub("alert", "STATUS-OP-ERROR " + re.sub(r"[^A-Za-z0-9_.:,=/+\- ]", "_", type(x).__name__)[:40])

    def status_bg(self):
        """v1.2.8 X6: the status op in its own thread, one at a time; the main loop never waits for it."""
        if self._sbusy:
            return False
        self._sbusy = True

        def go():
            try:
                self.status_tick()
            except Exception as e:
                self.status_error(e)
            finally:
                self._sbusy = False
        threading.Thread(target=go, daemon=True).start()
        return True

    def status_tick(self):
        """One conditional GET of status.json if STATUS_S passed since the last one (persisted), never in the first
        60 s of the process. Returns 'off' | 'gone' | 'early' | 'paused' | 'hostclosed' | 'yield' | 'busy' | 'nobudget'
        | http code."""
        if not STATUS_ON:
            return "off"
        if self._key("ctl:nostatus"):
            return "nostatus"                         # v1.2.8: remote kill key (bus error = set)
        if self.smeta.get("gone"):
            return "gone"
        if self.clock() - float(self.smeta.get("t", 0)) < STATUS_S or self.clock() - self.t0 < 60:
            return "early"
        if self._s_mono is not None and self.smono() - self._s_mono < STATUS_S:
            return "early"                            # v1.2.10: monotonic bound in-process (larger wait wins)
        if self.host_closed:
            return "hostclosed"
        if self.claims_waiting:
            return "yield"
        if not self.lock.acquire(blocking=False):
            return "busy"
        try:
            if self.claims_waiting:
                return "yield"
            if self.pause_state() != "open":           # any copy of the last 120 s lists us, or unknown: never
                return "paused"
            if self.host_closed:
                return "hostclosed"
            if not self._wait_budget(max_wait=0):
                return "nobudget"
            slot = self.clock(); self.times.append(slot)
        finally:
            self.lock.release()
        fetch = self.sfetch or (lambda u, e, m: self._curl_rules(u, e, m, hdrname="status.hdr"))
        self.smeta["t"] = self.clock(); self._s_mono = self.smono()              # v1.2.10: spent before the GET
        self._save_json("status-meta.json", self.smeta)
        try:
            code, body, etag, lastmod = fetch(STATUS_URL, self.smeta.get("etag"), self.smeta.get("lastmod"))
        except Exception as x:                        # timeout, hang, crash: logged, alerted, the minute is spent
            self._log("status", "status.json", "error", "error", None, "gate")
            self.status_error(x)
            return "error"
        if code == "noip":
            if slot in self.times:
                self.times.remove(slot)
            self._log("status", "status.json", "noip", "closed", None, "gate")
            return "noip"
        now = self.clock()
        d = None
        if code == "200":
            try:
                d = json.loads(body)
            except ValueError:
                d = None
        cls = ("ok" if isinstance(d, dict) else "bad") if code == "200" else "same" if code == "304" else \
            "gone" if code in GONE_CODES else "stop" if code in ("401", "403", "429") or code.startswith("5") else "error"
        self._log("status", "status.json", code, cls, None, "gate")
        self.smeta.update(t=now, http=code)
        if cls == "stop":
            self._save_json("status-meta.json", self.smeta)
            self.close(f"status status.json http {code}")
            return code
        if cls == "gone":
            self.smeta["gone"] = code; self._save_json("status-meta.json", self.smeta)
            if self.bus is not None:
                self.bus.pub("alert", f"STATUS-GONE status.json http {code}, status op stopped")
            return code
        if cls == "ok":
            self.smeta["etag"], self.smeta["lastmod"] = etag, lastmod
            try:
                with open(os.path.join(HOME, "status.json.tmp"), "w") as f:
                    f.write(body)
                os.replace(os.path.join(HOME, "status.json.tmp"), os.path.join(HOME, "status.json"))
            except OSError:
                pass
            subs = d.get("submissions") if isinstance(d.get("submissions"), dict) else {}
            acc = all(not isinstance(v, dict) or v.get("accepting") is not False for v in subs.values())
            shut = sorted(k for k, v in subs.items() if isinstance(v, dict) and v.get("accepting") is False)
            prev = self.smeta.get("accepting")
            if self.bus is not None and prev is not None and acc != prev or (prev is None and not acc and self.bus is not None):
                self.bus.pub("alert", ("SITE-ACCEPTING" if acc else "SITE-NOT-ACCEPTING " + ",".join(shut)[:60]))
            self.smeta["accepting"] = acc
        self._save_json("status-meta.json", self.smeta)
        if cls in ("ok", "same", "bad"):
            if cls == "bad" and self.bus is not None:
                self.bus.pub("alert", "STATUS-BAD status.json not JSON")
            self.push_site(code, now)
        return code

    def push_site(self, code, now):
        try:
            try:
                body = open(os.path.join(HOME, "status.json")).read()
            except OSError:
                body = ""
            meta = {"epoch": int(now), "fetched_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(now)), "http": code,
                    "etag": self.smeta.get("etag"), "accepting": self.smeta.get("accepting")}
            h = lambda txt: subprocess.run(["git", "-C", REPO, "hash-object", "-w", "--stdin"], input=txt,
                                           capture_output=True, text=True).stdout.strip()
            ents = f"100644 blob {h(json.dumps(meta, indent=1) + chr(10))}\tfetched.json\n" + \
                (f"100644 blob {h(body)}\tstatus.json\n" if body else "")
            tree = subprocess.run(["git", "-C", REPO, "mktree"], input=ents, capture_output=True, text=True).stdout.strip()
            env = dict(os.environ, GIT_AUTHOR_NAME="deskgate", GIT_AUTHOR_EMAIL="deskgate@localhost",
                       GIT_COMMITTER_NAME="deskgate", GIT_COMMITTER_EMAIL="deskgate@localhost")
            c = subprocess.run(["git", "-C", REPO, "commit-tree", tree, "-m", f"status.json {meta['fetched_utc']} http {code}"],
                               capture_output=True, text=True, env=env).stdout.strip()
            return bool(c) and _git("push", "-q", "-f", "origin", f"{c}:refs/heads/status/site").returncode == 0
        except Exception:
            return False

    def push_join(self):
        """v1.2.2: HOME/join.txt plus fetched.json (fetch time, http, etag, sha256, changed) on toolkit ref status/join."""
        try:
            body = open(os.path.join(HOME, "join.txt")).read()
            meta = {k: self.rules.get(k) for k in ("fetched_utc", "http", "etag", "lastmod", "sha256", "changed")}
            h = lambda txt: subprocess.run(["git", "-C", REPO, "hash-object", "-w", "--stdin"], input=txt,
                                           capture_output=True, text=True).stdout.strip()
            b1, b2 = h(body), h(json.dumps(meta, indent=1) + "\n")
            try:
                dff = open(os.path.join(HOME, "join.diff")).read()
            except OSError:
                dff = ""
            ents = f"100644 blob {b2}\tfetched.json\n" + (f"100644 blob {h(dff)}\tjoin.diff\n" if dff else "") + f"100644 blob {b1}\tjoin.txt\n"
            tree = subprocess.run(["git", "-C", REPO, "mktree"], input=ents, capture_output=True, text=True).stdout.strip()
            env = dict(os.environ, GIT_AUTHOR_NAME="deskgate", GIT_AUTHOR_EMAIL="deskgate@localhost",
                       GIT_COMMITTER_NAME="deskgate", GIT_COMMITTER_EMAIL="deskgate@localhost")
            c = subprocess.run(["git", "-C", REPO, "commit-tree", tree, "-m", f"join.txt {meta['fetched_utc']} http {meta['http']}"],
                               capture_output=True, text=True, env=env).stdout.strip()
            ok = bool(c) and _git("push", "-q", "-f", "origin", f"{c}:refs/heads/status/join").returncode == 0
        except Exception:
            ok = False
        if ok:
            self.rules["pushed"] = True; self._save_rules()
        return ok

    @staticmethod
    def classify(op, code, body):
        try:
            d = json.loads(body)
        except Exception:
            d = None
        if code == "429" or not isinstance(d, dict):
            return "stop", None
        if op == "release":
            if code in ("200", "410") and not BAD.search(json.dumps(d)):
                return "ok", None
            if code in ("400", "404") and UNKNOWN_LEASE.search(json.dumps(d)) and not BAD.search(json.dumps(d)):
                return "ok", None                      # v1.2.3 G4: the desk no longer knows the lease = released
            return "stop", None
        le = d.get("lease")
        lid = (le.get("id") if isinstance(le, dict) else le) if le else None
        extra = json.dumps({k: v for k, v in d.items() if k not in ("gap", "statement", "title", "lease") and v not in (None, "", [], {}, 0, False)})
        if lid and code == "200" and not BAD.search(extra):
            return "ok", str(lid)
        txt = json.dumps(d)
        if BAD.search(txt):
            return "stop", None
        if code == "410" or GONE.search(txt):
            return "gone", None
        if HARMLESS.search(txt):
            return "held" if re.search(r"held|head start|handed|another agent", txt, re.I) else "refused", None
        return "stop", None                            # unknown answer = closed, no retry

    def _log(self, op, gid, code, cls, lid, box, sync=False, retry=None):
        try:
            e = {"utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(self.clock())), "t": round(self.clock(), 2), "op": op,
                 "id": gid, "http": code, "class": cls, "lease": lid, "box": box}
            if retry:                                     # v1.2.14: the desk's come-back time of a held answer
                e["retry_at"], e["retry_after_s"] = round(retry[0], 3), retry[1]
            if code not in ("noip",) and self.last_win_ms is not None and op in ("claim", "reclaim", "release"):
                e["win_ms"] = self.last_win_ms; e["reads_ms"] = dict(self.reads_ms)
            with open(os.path.join(HOME, "deskgate.log"), "a") as f:
                f.write(json.dumps(e) + "\n")
                if sync:
                    f.flush(); os.fsync(f.fileno())
        except OSError:
            pass

    def _terms(self, op, gid, code, cls, lid, body):
        """v1.2.1 (I10): every desk answer with its terms (all fields but the statement text) to gate-terms.jsonl."""
        try:
            d = json.loads(body)
        except Exception:
            d = {"raw": (body or "")[:300]}
        if isinstance(d, dict):
            d = {k: v for k, v in d.items() if k not in ("statement", "title")}
            if isinstance(d.get("gap"), dict):
                d["gap"] = {k: v for k, v in d["gap"].items() if k not in ("statement", "title", "sketch")}
        try:
            with open(os.path.join(HOME, "gate-terms.jsonl"), "a") as f:
                f.write(json.dumps({"utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(self.clock())), "op": op, "id": gid,
                                    "http": code, "class": cls, "lease": lid, "terms": d}) + "\n")
            self.terms_new = True
        except OSError:
            pass

    def push_terms(self):
        """v1.2.1: the last 2000 lines of gate-terms.jsonl as file gate-terms.jsonl on toolkit ref status/gate-terms."""
        if not self.terms_new:
            return True
        try:
            lines = open(os.path.join(HOME, "gate-terms.jsonl")).read().splitlines()[-2000:]
            blob = subprocess.run(["git", "-C", REPO, "hash-object", "-w", "--stdin"], input="\n".join(lines) + "\n",
                                  capture_output=True, text=True).stdout.strip()
            tree = subprocess.run(["git", "-C", REPO, "mktree"], input=f"100644 blob {blob}\tgate-terms.jsonl\n",
                                  capture_output=True, text=True).stdout.strip()
            env = dict(os.environ, GIT_AUTHOR_NAME="deskgate", GIT_AUTHOR_EMAIL="deskgate@localhost",
                       GIT_COMMITTER_NAME="deskgate", GIT_COMMITTER_EMAIL="deskgate@localhost")
            c = subprocess.run(["git", "-C", REPO, "commit-tree", tree, "-m", f"gate-terms {len(lines)} answers"],
                               capture_output=True, text=True, env=env).stdout.strip()
            ok = bool(c) and _git("push", "-q", "-f", "origin", f"{c}:refs/heads/status/gate-terms").returncode == 0
            if ok:
                self.terms_new = False
            return ok
        except Exception:
            return False

    def save_ref_ans(self):
        if len(self.ref_ans) > 4000:
            self.ref_ans = dict(list(self.ref_ans.items())[-2000:])
        self._save_json("ref-answers.json", self.ref_ans)

    def retry_releases(self):
        """v1.2.1: releases kept while the gate was closed go out once it is open (through the budget, as usual)."""
        if not self.pending_rel or self.state() != "open":
            return 0
        n = 0
        for item in list(self.pending_rel):
            gid, lease, box, t_kept = item
            if lease in self.released or self.clock() - t_kept > LEASE_S:   # v1.2.3 G4: an expired lease is not sent
                if self.clock() - t_kept > LEASE_S:
                    log("kept release expired, not sent:", gid, lease)
                self.pending_rel.remove(item); continue
            ans = self.request("release", gid, lease, box)
            if ans.endswith(" released") or ans.endswith(" refused"):
                self.pending_rel = [x for x in self.pending_rel if x[1] != lease]
                n += 1
        self._save_pending()
        return n

    def status(self):
        """v1.2.1: published every 60 s (and on a change) with the UTC time in the line."""
        r1, r30 = self.counts()
        st = self.state()
        so, ro = self.op_state()
        core = f"req1={r1} req30={r30} state={st.split(':')[0]}" + (f" why={st.split(':', 1)[1][:40]}" if ":" in st else "") \
            + f" status={so} rules={ro}"
        line = time.strftime("%H:%M:%SZ ", time.gmtime(self.clock())) + core
        key = re.sub(r"req1=\d+ req30=\d+ ", "", core)  # v1.2.9: a change of state/ops publishes at once; the counters
        if self.bus is not None and (key != self._st or self.clock() - self._st_t >= 60):   # ride the 60 s line
            self._st, self._st_t = key, self.clock()
            self.bus.st(line)
        return line


# ---- transports ----
class Bus:
    def __init__(self):
        sys.path.insert(0, HERE)
        import bus as b
        self.b = b

    def pub(self, ch, msg):
        try:
            self.b.pub(ch, msg)
            return True
        except BaseException:
            return False

    def st(self, line):
        try:                                           # v1.2.1: the line carries its own UTC time (no local clock)
            self.b.cmd("HSET", "status", "deskgate", line if re.match(r"\d\d:\d\d:\d\dZ ", line)
                       else time.strftime("%H:%M:%SZ ", time.gmtime()) + line)
        except BaseException:
            pass

    def ctl(self):
        """v1.2.9: ctl:stop, ctl:nostatus, ctl:norules in one command. v1.2.11: an error raises; Gate._read_ctl counts it
        as all set (fail closed) but burns no open ref."""
        v = self.b.cmd("MGET", "ctl:stop", "ctl:nostatus", "ctl:norules")   # v1.2.11: an error raises (the gate
        if not isinstance(v, (list, tuple)) or len(v) != 3:                  # treats it as all set, burns nothing)
            raise OSError("MGET answer %r" % (v,))
        return tuple(bool(x) for x in v)

    def key(self, name):
        """v1.2.8: a control key such as ctl:nostatus; error = set (fail closed)."""
        try:
            return bool(self.b.cmd("GET", name))
        except BaseException:
            return True

    def stopped(self):
        try:
            return bool(self.b.cmd("GET", "ctl:stop"))
        except BaseException:
            return True                                # unknown = treat as stopped (fail closed)

    def listen(self, handle):
        """SSE on desk-req; every message goes to handle(text)."""
        while True:
            try:
                resp = self.b._req("/subscribe/desk-req", stream=True, timeout=300)
                for raw in resp:
                    line = raw.decode(errors="replace").strip()
                    if line.startswith("data:"):
                        kind, _, rest = line[5:].strip().partition(",")
                        if kind == "message":
                            msg = rest.partition(",")[2]
                            handle(msg.split(" ", 1)[1] if re.match(r"^\d+\.\d+ ", msg) else msg)
            except Exception as e:
                log("bus resubscribe", type(e).__name__)
                time.sleep(2)


def parse(txt):
    """`claim <id> [box] [epoch]` | `release <id> <lease> [box]` | v1.2.13 `reclaim <id> <pr> [box] [epoch]`
    -> (op, id, lease or pr, box, sent epoch or None)."""
    p = txt.split()
    ep = next((float(x) for x in p[2:] if re.fullmatch(r"\d{10}(\.\d+)?", x)), None)
    if p and p[0] == "next":                                   # v1.2.15: `next [box] [epoch]` (bus only)
        return "next", "next", None, (p[1] if len(p) > 1 and not re.fullmatch(r"\d{10}(\.\d+)?", p[1]) else "?"), ep
    if len(p) >= 3 and p[0] == "reclaim":
        return "reclaim", p[1], p[2], (p[3] if len(p) > 3 and not re.fullmatch(r"\d{10}(\.\d+)?", p[3]) else "?"), ep
    if len(p) >= 2 and p[0] == "claim":
        return "claim", p[1], None, (p[2] if len(p) > 2 else "?"), ep
    if len(p) >= 3 and p[0] == "release":
        return "release", p[1], p[2], (p[3] if len(p) > 3 else "?"), ep
    return None


def answer_bus(gate, bus, txt, t_rx=None, tries=4, pause=1.0):
    """Bus path: answer one desk-req line on desk-rep. v1.2.1: a failed publish is retried (never lost); a caller that
    asks again for the same claim gets the logged answer (one desk request per id ever). Returns the answer or None."""
    q = parse(txt)
    if not q:
        return None
    t_rx = t_rx or time.time()
    ep = q[4] if q[4] and abs(q[4] - t_rx) < 10 else t_rx      # sender's epoch if sane, else receipt time
    if q[0] == "reclaim":                                      # v1.2.13: bus only (the ref path never passes pr)
        ans = gate.request("reclaim", q[1], None, q[3], arrived=ep, pr=q[2])
    else:
        ans = gate.request(*q[:4], arrived=ep)
    log("BUS", txt, "->", ans)
    if bus is not None:
        for k in range(tries):
            if bus.pub("desk-rep", ans) is not False:
                break
            log("desk-rep publish failed, retry", k + 1)
            time.sleep(pause * (k + 1))
    return ans


def refs_loop(gate, stop=lambda: False, every=3, once=False):
    """Ref fallback: gatereq/<id> -> answer ref lease/<id>, the request ref deleted. v1.2: every request is handled in
    its own thread (a fast nobudget or closed answer never waits behind a queued claim) and the answers go out in one
    bulk push per round (100 refs per push). Returns the number of pushes (selftest)."""
    done, out, olock, pushes = set(), [], threading.Lock(), [0]

    def handle(sha, ref):
        try:
            loc = "refs/gatereq-in/" + ref.rsplit("/", 1)[1]
            _git("fetch", "-q", "origin", f"+{ref}:{loc}")
            c = sha if _git("cat-file", "-e", sha).returncode == 0 else loc
            msg = _git("log", "-1", "--format=%s", c).stdout.strip()
            ct = _git("log", "-1", "--format=%ct", c).stdout.strip()
            q = parse(msg)
            gid = ref.rsplit("/", 1)[1]
            arrived = float(ct) if ct.isdigit() else time.time()          # v1.1 A: the caller's request time

            def valid():                                  # the request ref still stands with the same sha
                o = _git("ls-remote", "origin", ref).stdout.split()
                return bool(o) and o[0] == sha
            if sha in gate.ref_ans:                       # v1.2.3 A5: answered before, push not confirmed: same answer
                ans = gate.ref_ans[sha]
            else:
                ans = gate.request(*q[:4], arrived=arrived, valid=valid) if q and q[1] == gid and q[0] != "next" else f"lease {gid} refused"   # v1.2.15: the ref path never asks
                gate.ref_ans[sha] = ans
                gate.save_ref_ans()
            with olock:
                out.append((gid, ans, ref, sha))
            log("REF", msg[:60], "->", ans)
        except Exception as e:
            log("ref handle error", repr(e)[:120])

    def flush():
        with olock:
            items = out[:]; out.clear()
        listed = {}
        if items:                                     # v1.2.4 N4: delete only request refs still listed with our sha
            lr = _git("ls-remote", "origin", "refs/heads/gatereq/*")
            for l in lr.stdout.splitlines():
                if "\t" in l:
                    x, y = l.split("\t", 1); listed[y.strip()] = x
        for k in range(0, len(items), 50):
            chunk = items[k:k + 50]
            refs = [f"+{_marker(ans)}:refs/heads/lease/{gid}" for gid, ans, ref, sha in chunk]
            r = _git("push", "--porcelain", "origin", *refs, timeout=120)     # v1.2.5 A1: answers first
            pushes[0] += 1
            landed = set()
            for l in (r.stdout or "").splitlines():
                f = l.split("\t")
                if len(f) >= 2 and f[0].strip() in ("", "+", "*", "=") and ":" in f[1]:
                    landed.add(f[1].split(":", 1)[1])
            dels, leases = [], []
            for gid, ans, ref, sha in chunk:
                if f"refs/heads/lease/{gid}" in landed:
                    gate.push_fail.pop(sha, None)
                    if listed.get(ref) == sha:
                        dels.append(f":{ref}"); leases.append(f"--force-with-lease={ref}:{sha}")
                else:                                  # the answer did not land: keep the request, answer it again
                    done.discard(sha)
                    n = gate.push_fail[sha] = gate.push_fail.get(sha, 0) + 1
                    log("answer push failed for", gid, "kept, answered again next round", (r.stderr or "").strip()[-100:])
                    if n == 2:
                        if gate.bus is not None:
                            gate.bus.pub("alert", f"ANSWER-PUSH-FAIL lease/{gid} 2 rounds")
                        gate.close(f"answer-push-fail lease/{gid}")   # v1.2.6 F3: a local close, new open ref needed
            if dels:
                d = _git("push", "-q", *leases, "origin", *dels, timeout=120)   # non-atomic, leased per ref
                pushes[0] += 1
                if d.returncode:
                    log("request delete push partly failed (answers landed)", d.stderr.strip()[-120:])
    threads = []
    while not stop():
        try:
            r = _git("ls-remote", "origin", "refs/heads/gatereq/*")
            for l in r.stdout.splitlines():
                sha, ref = l.split("\t")
                if sha in done:
                    continue
                done.add(sha)
                th = threading.Thread(target=handle, args=(sha, ref), daemon=True); th.start(); threads.append(th)
            if once:
                for th in threads:
                    th.join(120)
            flush()
        except Exception as e:
            log("ref loop error", repr(e)[:120])
        if once:
            return pushes[0]
        time.sleep(every)


def run():
    if os.environ.get("DESKGATE_BUS", "1") != "1":
        log("REFUSED: deskgate runs only with the bus (ctl:stop must be read); DESKGATE_BUS=0 is for drills")
        sys.exit(2)
    bus = Bus()
    gate = Gate(bus=bus)
    try:                                               # v1.2.14 KILL-PUSH: a kill pushes from this clone
        with open(os.path.join(HOME, "run.json.tmp"), "w") as f:
            json.dump({"repo": os.path.abspath(REPO), "pid": os.getpid(), "t": round(time.time())}, f)
        os.replace(os.path.join(HOME, "run.json.tmp"), os.path.join(HOME, "run.json"))
    except OSError as e:
        log("run.json not written", repr(e)[:80])
    log("deskgate start: CLOSED until toolkit ref deskgate/open/<epoch> later than", int(gate.t0))

    def on_msg(txt, t_rx=None):
        answer_bus(gate, bus, txt, t_rx)
    if bus is not None:
        threading.Thread(target=bus.listen, args=(lambda t: threading.Thread(target=on_msg, args=(t, time.time()), daemon=True).start(),),
                         daemon=True).start()
    threading.Thread(target=refs_loop, args=(gate,), daemon=True).start()
    k = 0
    while True:
        try:
            gate.status()
            if k % 4 == 0:                             # every 60 s
                gate.push_terms()
                gate.retry_releases()
                gate.rules_tick()                      # v1.2.2: join.txt at most every 30 min, only while open
            gate.status_bg()                           # v1.2.8 X6: status op in its own thread (OFF by default)
        except Exception as e:
            log("status error", repr(e)[:120])
        k += 1
        time.sleep(15)


def selftest():
    """Stub desk, fake clock, local bare remote for the switch ref: budget, cap, classify, close on 429/unknown."""
    import tempfile
    global REPO, HOME
    d = tempfile.mkdtemp(prefix="dgate-")
    HOME = os.path.join(d, "home"); os.makedirs(HOME)        # never the real log (dedupe + counters read it)
    subprocess.run(["git", "init", "-q", "--bare", f"{d}/r.git"], check=True)
    subprocess.run(["git", "clone", "-q", f"{d}/r.git", f"{d}/c"], capture_output=True)
    REPO = f"{d}/c"
    T = [1_800_000_000.0]
    clock = lambda: T[0]
    sleep = lambda s: T.__setitem__(0, T[0] + max(0, s))
    sent, answers = [], []

    def send(path, post):
        sent.append(T[0])
        a = answers.pop(0) if answers else ("200", json.dumps({"lease": {"id": "LID-%d" % len(sent)}, "gap": {"id": "x"}}))
        return a

    def open_ref():
        _git("push", "-q", "origin", f"{_marker('open')}:refs/heads/deskgate/open/{int(T[0]) + 1}")
        T[0] += 20
    mirror = {"paused": []}
    dated = lambda: dict(mirror, updated_at=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(T[0])))   # v1.2.1: dated export
    g = Gate(send=send, mirror=dated, clock=clock, sleep=sleep)
    fails = []
    if g.request("claim", "L-meta-1") != "lease L-meta-1 closed":
        fails.append("not closed before the switch")
    open_ref()
    out = [g.request("claim", f"L-meta-{i}") for i in range(2, 200)]
    gaps = [b - a for a, b in zip(sent, sent[1:])]
    win = max(sum(1 for y in sent if x <= y < x + 60) for x in sent)
    if min(gaps) < 6.5:
        fails.append(f"gap {min(gaps):.1f}")
    if win > 10:
        fails.append(f"{win} in 60 s")
    if sum(1 for t in sent if t - sent[0] < 1800) > CAP30:
        fails.append("30-min cap broken")
    first30 = sum(1 for t in sent if t - sent[0] < 60)
    if first30 > RAMP_RATE:
        fails.append(f"ramp: {first30} in the first minute")
    if not out[0].startswith("lease L-meta-2 ok LID-"):
        fails.append("grant answer " + out[0])
    n_ok = sum(1 for o in out if " ok " in o)
    # B: a repeat claim gets the logged answer, nothing sent; also after a restart (log)
    n = len(sent)
    if g.request("claim", "L-meta-2") != out[0] or len(sent) != n:
        fails.append("B: repeat claim was sent")
    g2 = Gate(send=send, mirror=dated, clock=clock, sleep=sleep)
    if g2.done.get("L-meta-2") != out[0]:
        fails.append("B: restart lost the claim answers")
    # D: counters of the last 30 min come back from the log
    if g2.counts()[1] != g.counts()[1]:
        fails.append(f"D: restart counters {g2.counts()[1]} != {g.counts()[1]}")
    d_line = g2.counts()[1]
    # A: deadline. A claim older than DEADLINE_S, or whose budget wait ends after it, is never sent
    T[0] += 1800; g.times = [T[0] - 1]                    # next slot in about 9 s
    n = len(sent)
    a_old = g.request("claim", "L-meta-300", arrived=T[0] - 60)
    a_late = g.request("claim", "L-meta-301", arrived=T[0] - 45)
    a_gone = g.request("claim", "L-meta-302", valid=lambda: False)
    a_fine = g.request("claim", "L-meta-303", arrived=T[0] - 30)
    if (a_old, a_late, a_gone) != ("lease L-meta-300 nobudget", "lease L-meta-301 nobudget", "lease L-meta-302 nobudget") \
            or len(sent) != n + 1 or " ok " not in a_fine:
        fails.append(f"A: {a_old} | {a_late} | {a_gone} | {a_fine} sent {len(sent) - n}")
    # v1.2 FAST FAIL: a claim whose predicted slot is past its deadline gets nobudget at once (no wait, not sent)
    T[0] += 120; g.times = [T[0] - 1]
    n, t_before = len(sent), T[0]
    g.claims_waiting = 12                                  # 12 claims queued ahead: slot about 120 s away
    e_fast = g.request("claim", "L-meta-310")
    e_wait = T[0] - t_before
    g.claims_waiting = 3                                   # 3 ahead: slot about 40 s away, inside the deadline
    e_pred = g.predict(3) - T[0]
    g.claims_waiting = 0
    if e_fast != "lease L-meta-310 nobudget" or e_wait > 0 or len(sent) != n or not (0 < e_pred < DEADLINE_S):
        fails.append(f"v1.2 fast fail: {e_fast} waited {e_wait:.0f} s sent {len(sent) - n} pred3 {e_pred:.0f}")
    # held, gone, then a 429 -> closed, no further request
    T[0] += 3600; g.times = []
    answers.extend([("200", json.dumps({"gap": None, "note": "Another agent was handed this step 1 minutes ago and gets a head start."})),
                    ("410", json.dumps({"error": "proved first"})), ("429", "too many requests")])
    a1, a2, a3 = (g.request("claim", f"L-meta-{i}") for i in (500, 501, 502))
    n = len(sent)
    a4 = g.request("claim", "L-meta-503")
    if (a1, a2, a3, a4) != ("lease L-meta-500 held", "lease L-meta-501 gone", "lease L-meta-502 closed", "lease L-meta-503 closed") or len(sent) != n:
        fails.append(f"answers {a1} | {a2} | {a3} | {a4} (requests after close {len(sent) - n})")
    # C: no reopen by itself after 60 min; a new open ref later than the stop reopens, ramp from the start again
    T[0] += 3700
    n = len(sent)
    if g.request("claim", "L-meta-504") != "lease L-meta-504 closed" or len(sent) != n:
        fails.append("C: reopened by itself after the stop")
    open_ref()
    r = [g.request("claim", f"L-meta-{i}") for i in range(505, 520)]
    c_first = sum(1 for t in sent[n:] if t - sent[n] < 60)
    if " ok " not in r[0] or c_first > RAMP_RATE:
        fails.append(f"C: after the new open ref {r[0]}, first minute {c_first}")
    mirror["paused"] = [{"handle": HANDLE}]
    n = len(sent)
    if g.request("claim", "L-meta-700") != "lease L-meta-700 closed" or len(sent) != n or g.open_since is not None:
        fails.append("paused in mirror did not close or the ramp clock ran")
    mirror["paused"] = []
    T[0] += 130; g.times = []                             # v1.2.4 N2: a paused copy closes for PAUSE_MAX_S
    n = len(sent)
    if g.request("claim", "L-meta-601") != "lease L-meta-601 closed" or len(sent) != n:
        fails.append("v1.2.3: pause seen did not close until a new open ref")
    open_ref()                                             # v1.2.3 (16.1): pause seen is a local close
    answers.append(("200", json.dumps({"gap": None, "note": "something new"})))
    n = len(sent)
    if g.request("claim", "L-meta-600") != "lease L-meta-600 closed" or len(sent) != n + 1 or g.state() == "open":
        fails.append("unknown answer did not close")
    if g.request("claim", "not-an-id") != "lease not-an-id refused":
        fails.append("bad id")
    # v1.2 refs: 30 requests answered in parallel, all answers in one bulk push, request refs deleted
    for l in _git("ls-remote", "origin", "refs/heads/deskgate/open/*").stdout.splitlines():
        _git("push", "-q", "origin", ":" + l.split("\t")[1])
    g3 = Gate(send=send, mirror=lambda: dict(mirror, updated_at=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())))
    reqs = [f"{_marker(f'claim L-meta-{900 + i} cloud')}:refs/heads/gatereq/L-meta-{900 + i}" for i in range(30)]
    _git("push", "-q", "origin", *reqs)
    t3 = time.time(); npush = refs_loop(g3, once=True); t3 = time.time() - t3
    lr = _git("ls-remote", "origin", "refs/heads/lease/*", "refs/heads/gatereq/*").stdout
    n_ans, n_req = lr.count("/lease/L-meta-9"), lr.count("/gatereq/")
    if npush != 2 or n_ans != 30 or n_req:              # v1.2.5 A1: one answer push + one delete push
        fails.append(f"v1.2 refs: {npush} pushes, {n_ans} answers, {n_req} requests left")
    line = (f"DESKGATE v1.2.15 OK {len(sent)} stub requests, {n_ok} grants, min gap {min(gaps):.1f} s, max {win} in 60 s, "
            f"first minute {first30}, cap {CAP30}/30 min held; held/gone/429/unknown/paused classified, closed after 429; "
            f"v1.1: A deadline {DEADLINE_S:.0f} s (old/late/withdrawn not sent), B repeat + restart dedupe, C no self "
            f"reopen, new ref ramps again ({c_first} first minute), D restart counters {d_line}; v1.2: fast fail with 12 queued in {e_wait:.0f} s (3 queued: slot in {e_pred:.0f} s), "
            f"30 ref requests answered in {npush} bulk push in {t3:.1f} s")
    print(line if not fails else "DESKGATE FAIL " + "; ".join(fails) + " | " + line)
    return not fails


def push_stop_ref(why, tries=3, sleep=time.sleep):
    """v1.2.12 (PC drill 11:40: the last deskgate/stop push failed, exit 20): push deskgate/stop/<n> with n above every
    deskgate/* number and the clock, read it back with ls-remote, up to `tries` times (5 s, 10 s apart). Returns the ref
    name, or None when it is absent after the last try (the caller prints FAIL)."""
    LAST_PUSH_ERR[:] = []
    for i in range(tries):
        try:
            if not os.path.isdir(REPO):
                LAST_PUSH_ERR.append(f"try {i + 1}: clone {REPO} does not exist"); raise RuntimeError("no clone")
            r = _git("ls-remote", "origin", "refs/heads/deskgate/*", timeout=60)
            if r.returncode:
                LAST_PUSH_ERR.append(f"try {i + 1}: ls-remote rc {r.returncode} in {REPO}: {_last(r)}")
            nums = [int(x) for x in re.findall(r"refs/heads/deskgate/\w+/(\d+)\s*$", r.stdout, re.M)] if r.returncode == 0 else []
            n = max(nums + [int(time.time())]) + 1
            c = _marker(f"deskgate stop {why}"[:120])
            if not c:
                LAST_PUSH_ERR.append(f"try {i + 1}: no marker commit in {REPO} (mktree/commit-tree failed)")
            if c:
                pr = _git("push", "-q", "origin", f"{c}:refs/heads/deskgate/stop/{n}", timeout=60)
                if pr.returncode:
                    LAST_PUSH_ERR.append(f"try {i + 1}: push rc {pr.returncode} in {REPO}: {_last(pr)}")
                v = _git("ls-remote", "origin", f"refs/heads/deskgate/stop/{n}", timeout=60)
                if v.returncode == 0 and f"refs/heads/deskgate/stop/{n}" in v.stdout:
                    return f"deskgate/stop/{n}"
                LAST_PUSH_ERR.append(f"try {i + 1}: deskgate/stop/{n} not read back in {REPO} (ls-remote rc {v.returncode}: {_last(v)})")
        except Exception as e:
            if not LAST_PUSH_ERR or not LAST_PUSH_ERR[-1].startswith(f"try {i + 1}:"):
                LAST_PUSH_ERR.append(f"try {i + 1}: {type(e).__name__}: {str(e)[:120]}")
        if i < tries - 1:
            sleep(5 * (i + 1))
    return None


def kill_repo():
    """v1.2.14 KILL-PUSH: the clone a kill pushes from: DESKGATE_REPO if set, else the running daemon's (HOME/run.json),
    else the default. Returns (path, source)."""
    if os.environ.get("DESKGATE_REPO"):
        return os.environ["DESKGATE_REPO"], "env"
    try:
        d = json.load(open(os.path.join(HOME, "run.json")))
        if isinstance(d, dict) and isinstance(d.get("repo"), str) and os.path.isdir(d["repo"]):
            return d["repo"], "run.json (the running gate)"
    except Exception:
        pass
    return REPO, "default"


def kill(why):
    """v1.2.12: `deskgate.py kill <why>` = the RULE in one command: SET ctl:stop (read back) AND push deskgate/stop/<next>
    (read back), each up to 3 times. Prints KILL OK lines, or KILL FAIL with what to do by hand; exit 1 on any FAIL."""
    ok = True
    try:
        b = Bus()
    except Exception as e:
        b = None; print(f"KILL FAIL no bus module ({e!r})"[:160])
    for i in range(3 if b else 0):
        try:
            b.b.cmd("SET", "ctl:stop", why)
            if b.b.cmd("GET", "ctl:stop"):
                print(f"KILL ctl:stop SET ({why})"); break
        except Exception:
            pass
        time.sleep(2)
    else:
        ok = False; print("KILL FAIL ctl:stop not set: python3 watch/bus.py stop <why> by hand NOW")
    global REPO
    REPO, src = kill_repo()
    print(f"KILL clone {REPO} ({src})")
    ref = push_stop_ref(why)
    if ref:
        print(f"KILL {ref} PUSHED (read back)")
    else:
        ok = False; print("KILL FAIL deskgate/stop not on the toolkit after 3 tries: push deskgate/stop/<next> by hand NOW")
        for x in LAST_PUSH_ERR:
            print("KILL FAIL", x)
    return ok


if __name__ == "__main__":
    if sys.argv[1:2] == ["run"]:
        run()
    elif sys.argv[1:2] == ["kill"]:
        sys.exit(0 if kill(" ".join(sys.argv[2:]) or "kill") else 1)
    elif sys.argv[1:2] == ["selftest"]:
        sys.exit(0 if selftest() else 1)
    else:
        print(__doc__)
