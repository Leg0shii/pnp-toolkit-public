#!/usr/bin/env python3
"""test_deskgate_rules.py <path/to/deskgate.py>: replay cases for the gate's rules-fetch op (join.txt, W5, Lead 06:15). Fake desk, fake join.txt server, fake clock, fake bus, local bare remote.
No network, no desk host, no data host. Each case prints PASS/FAIL with its cost (desk, join fetches, ls-remote, mirror)."""
import importlib.util, inspect, json, os, subprocess, sys, tempfile, time

PATH = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(__file__), "deskgate.py"))
D = tempfile.mkdtemp(prefix="dgrules-")
os.environ["DESKGATE_HOME"] = os.path.join(D, "home0")
os.environ["TZ"] = "UTC"; time.tzset()
os.environ["DESKGATE_RULES_ON"] = "1"                 # v1.2.4: the rules op is OFF by default; these cases test it ON
spec = importlib.util.spec_from_file_location("dg_under_test", PATH)
dg = importlib.util.module_from_spec(spec); spec.loader.exec_module(dg)
HANDLE = dg.HANDLE
ISO = lambda t: time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(t))
JOIN = "JOIN THE DESK\n" + "BE GENTLE WITH THE DESK. One request every few seconds at most. A handle that repeats is paused; slow down.\n" * 4
RESULTS = []
real_git = dg._git


class FakeBus:
    def __init__(self):
        self.stop, self.err, self.pubs, self.sts = False, False, [], []

    def pub(self, ch, msg):
        self.pubs.append((ch, msg)); return True

    def st(self, line):
        self.sts.append(line)

    def stopped(self):
        return True if self.err else self.stop


class Env:
    def __init__(self, name, home=None):
        self.d = os.path.join(D, name); os.makedirs(self.d)
        subprocess.run(["git", "init", "-q", "--bare", f"{self.d}/r.git"], check=True)
        subprocess.run(["git", "clone", "-q", f"{self.d}/r.git", f"{self.d}/c"], capture_output=True)
        dg.REPO = f"{self.d}/c"
        dg.HOME = home or os.path.join(self.d, "home"); os.makedirs(dg.HOME, exist_ok=True)
        self.T = [1_800_000_000.0]
        self.sent, self.fetched, self.fanswers, self.reads, self.mreads = [], [], [], [0], [0]
        self.paused = False; self.age = 0
        self.bus = FakeBus()

        def counting_git(*a, **k):
            if a and a[0] == "ls-remote":
                self.reads[0] += 1
            return real_git(*a, **k)
        dg._git = counting_git

    clock = lambda self: self.T[0]

    def sleep(self, s):
        self.T[0] += max(0, s)

    def send(self, path, post):
        self.sent.append((self.T[0], path))
        return "200", json.dumps({"lease": {"id": "LID-%d" % len(self.sent), "price": 60}, "gap": {"id": "x"}})

    def fetch(self, url, etag, lastmod):
        self.fetched.append((self.T[0], url, etag, lastmod))
        if self.fanswers:
            return self.fanswers.pop(0)
        return "200", JOIN, '"E1"', "Fri, 27 Nov 2026 06:00:00 GMT"

    def mirror(self):
        self.mreads[0] += 1
        return {"paused": [{"handle": HANDLE}] if self.paused else [], "updated_at": ISO(self.T[0] - self.age)}

    def ref(self, name):
        r = real_git("push", "-q", "origin", f"{dg._marker('x')}:refs/heads/{name}")
        assert r.returncode == 0, r.stderr

    def gate(self):
        try:
            return dg.Gate(send=self.send, mirror=self.mirror, bus=self.bus, clock=self.clock, sleep=self.sleep, fetch=self.fetch)
        except TypeError:                                  # no rules op: the gate takes no fetch transport
            return dg.Gate(send=self.send, mirror=self.mirror, bus=self.bus, clock=self.clock, sleep=self.sleep)

    def open(self):                                        # 61 s: past the gate's start-up minute (no fetch at start)
        self.ref(f"deskgate/open/{int(self.T[0]) + 1}")
        self.T[0] += 61

    def join_ref(self):
        if real_git("fetch", "-q", "origin", "status/join").returncode != 0:
            return None, None
        return (real_git("show", "FETCH_HEAD:join.txt").stdout,
                json.loads(real_git("show", "FETCH_HEAD:fetched.json").stdout or "{}"))

    def cost(self):
        return f"desk={len(self.sent)} join={len(self.fetched)} ls-remote={self.reads[0]} mirror={self.mreads[0]}"


def case(name, fn):
    e = None
    try:
        ok, e, detail = fn()
    except Exception as x:
        ok, detail = False, f"no rules op ({type(x).__name__}: {str(x)[:60]})"
    RESULTS.append(ok)
    print(f"{'PASS' if ok else 'FAIL'} {name}: {detail} [{e.cost() if e else '-'}]")


def tick(g):
    if hasattr(g, "op_state"):
        g.status()                         # v1.2.9: as run() does, the status line (and its ref/bus read) comes first
    return g.rules_tick()


def r1():   # case first (Lead): no fetch while paused
    e = Env("r1"); g = e.gate(); e.open(); e.paused = True
    a = tick(g)
    return len(e.fetched) == 0, e, f"paused -> {a}"


def r2():
    e = Env("r2"); g = e.gate(); e.open()
    n30 = g.counts()[1]; a = tick(g)
    body, meta = e.join_ref()
    logl = [json.loads(l) for l in open(os.path.join(dg.HOME, "deskgate.log")).read().splitlines()]
    ok = (len(e.fetched) == 1 and e.fetched[0][1].endswith("/join.txt") and g.counts()[1] == n30 + 1
          and any(l.get("op") == "rules" and l.get("http") == "200" for l in logl)
          and body == JOIN and meta.get("fetched_utc") == ISO(e.fetched[0][0]) and len(e.sent) == 0)
    return ok, e, f"open -> {a}, counted {g.counts()[1] - n30}, ref status/join {'join.txt+fetched.json' if body else 'missing'}"


def r3():   # every 30 min, conditional, 304 keeps the copy and moves the fetch time
    e = Env("r3"); g = e.gate(); e.open(); tick(g)
    seen = []
    for k in range(29):
        e.T[0] += 60; e.ref(f"deskgate/open/{int(e.T[0]) + 1}") if k == 14 else None; seen.append(tick(g))
    n29 = len(e.fetched)
    e.fanswers.append(("304", "", '"E1"', "Fri, 27 Nov 2026 06:00:00 GMT"))
    e.T[0] += 60; a = tick(g)
    body, meta = e.join_ref()
    ok = (n29 == 1 and len(e.fetched) == 2 and e.fetched[1][2] == '"E1"' and e.fetched[1][3]
          and body == JOIN and meta.get("http") == "304" and meta.get("fetched_utc") == ISO(e.fetched[1][0]))
    return ok, e, f"29 min: {n29} fetch, 30 min: {a} with If-None-Match {e.fetched[1][2] if len(e.fetched) > 1 else '-'}"


def r4():
    e = Env("r4"); g = e.gate(); e.open(); e.ref(f"deskgate/stop/{int(e.T[0])}"); e.T[0] += 1
    a = tick(g)
    return len(e.fetched) == 0, e, f"deskgate/stop live -> {a}"


def r5():
    e = Env("r5"); g = e.gate(); e.open(); e.ref(f"filing/stop/{int(e.T[0])}"); e.T[0] += 1
    a = tick(g)
    return len(e.fetched) == 0, e, f"filing/stop live (halted) -> {a}"


def r6():
    e = Env("r6"); g = e.gate(); e.open(); e.bus.stop = True
    a = tick(g)
    return len(e.fetched) == 0, e, f"bus ctl:stop -> {a}"


def r7():
    e = Env("r7"); g = e.gate(); e.T[0] += 20
    a = tick(g)
    return len(e.fetched) == 0, e, f"no open ref (off) -> {a}"


def r8():
    e = Env("r8"); g = e.gate(); e.open(); e.age = 600
    a = tick(g)
    return len(e.fetched) == 0, e, f"export 600 s old -> {a}"


def r9():   # 429 on join.txt closes the gate like a desk 429
    e = Env("r9"); g = e.gate(); e.open(); e.fanswers.append(("429", "slow down", None, None))
    a = tick(g); c = g.request("claim", "L-meta-1")
    return len(e.sent) == 0 and c.endswith(" closed") and bool(g.closed_at), e, f"429 -> {a}, next claim {c}"


def r10():  # through the budget: >= 6.5 s after the last desk request
    e = Env("r10"); g = e.gate(); e.open(); g.request("claim", "L-meta-1")
    for _ in range(20):                                   # v1.2.4 N3: no wait inside the tick, a later tick takes the slot
        tick(g)
        if e.fetched:
            break
        e.T[0] += 1
    gap = e.fetched[0][0] - e.sent[0][0] if e.fetched else -1
    return gap >= dg.GAP_S, e, f"gap after claim {gap:.1f} s"


def r11():  # a failed status/join push is pushed again on the next tick, no second fetch
    e = Env("r11"); g = e.gate(); e.open()
    hook = f"{e.d}/r.git/hooks/pre-receive"; flag = f"{e.d}/fail-once"
    open(hook, "w").write(f"#!/bin/sh\nif [ -e {flag} ]; then rm -f {flag}; exit 1; fi\nexit 0\n"); os.chmod(hook, 0o755)
    open(flag, "w").close()
    tick(g); b1, _ = e.join_ref()
    e.T[0] += 60; tick(g); b2, _ = e.join_ref()
    return b1 is None and b2 == JOIN and len(e.fetched) == 1, e, f"after fail {'ref' if b1 else 'none'}, next tick {'ref' if b2 else 'none'}"


def r12():  # due while closed: fetched on the first tick after the gate opens (not 30 min later)
    e = Env("r12"); g = e.gate(); e.T[0] += 20; a1 = tick(g)
    e.T[0] += 60; e.open(); a2 = tick(g)
    return len(e.fetched) == 1, e, f"closed -> {a1}, opened -> {a2}"


def r13():  # restart keeps the fetch time: no extra fetch inside 30 min
    e = Env("r13"); g = e.gate(); e.open(); tick(g)
    e.T[0] += 300; g2 = e.gate(); e.open(); a = tick(g2)
    return len(e.fetched) == 1, e, f"restart +5 min -> {a}"


def r14():  # the rules text names pauses and 'slow down': not a stop answer
    e = Env("r14"); g = e.gate(); e.open(); tick(g); c = g.request("claim", "L-meta-2")
    return " ok " in c and not g.closed_at, e, f"claim after fetch {c}"


def r15():  # the daemon loop runs it
    src = inspect.getsource(dg.run)
    return "rules_tick" in src, None, "run() calls rules_tick" if "rules_tick" in src else "run() has no rules op"


for n, f in [("R1 paused -> 0 join fetches", r1), ("R2 open -> 1 GET, counted, logged, on status/join", r2),
             ("R3 every 30 min, conditional, 304 keeps the copy", r3), ("R4 deskgate/stop -> 0", r4),
             ("R5 filing/stop (halted) -> 0", r5), ("R6 bus stop -> 0", r6), ("R7 gate off -> 0", r7),
             ("R8 stale export -> 0", r8), ("R9 429 closes the gate", r9), ("R10 budget gap", r10),
             ("R11 failed push re-pushed", r11), ("R12 due while closed -> fetched once open", r12),
             ("R13 restart keeps the 30 min", r13), ("R14 rules text is not a stop", r14), ("R15 run() calls it", r15)]:
    case(n, f)
dg._git = real_git
n_fail = RESULTS.count(False)
print(f"{'ALL PASS' if not n_fail else f'{n_fail} FAIL'} {len(RESULTS)} cases, {os.path.basename(PATH)} sha256 "
      + subprocess.run(["sha256sum", PATH], capture_output=True, text=True).stdout.split()[0][:16])
sys.exit(1 if n_fail else 0)
