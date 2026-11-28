#!/usr/bin/env python3
"""test_deskgate_v121.py <path/to/deskgate.py>: replay fixtures for GATE v1.2.1 (HARDENING 14, W5).
Fake desk, fake clock, fake bus, local bare remote for the refs. No network, no desk host, no data host.
Each case prints PASS or FAIL with its cost (desk requests, git ls-remote reads, mirror reads).
Fixtures: Y1 Y10/X11 Y11 Y12 Y16 Y17 Y19 (team/redteam/CHANNELS.md), go-names-stop (V5), status UTC/60 s, terms log.
Y18 (rival PR with empty pr_numbers) is a PC-watcher verdict, not a gate decision: reported N/A."""
import importlib.util, json, os, subprocess, sys, tempfile, time

PATH = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(__file__), "deskgate.py"))
D = tempfile.mkdtemp(prefix="dg121-")
os.environ["DESKGATE_HOME"] = os.path.join(D, "home0")
spec = importlib.util.spec_from_file_location("dg_under_test", PATH)
dg = importlib.util.module_from_spec(spec); spec.loader.exec_module(dg)
HANDLE = dg.HANDLE
ISO = lambda t: time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(t))
RESULTS = []


class Env:
    """One fresh world per case: bare remote + clone, fake clock, fake desk, fake bus, mirror sequence."""
    def __init__(self, name):
        self.d = os.path.join(D, name); os.makedirs(self.d)
        subprocess.run(["git", "init", "-q", "--bare", f"{self.d}/r.git"], check=True)
        subprocess.run(["git", "clone", "-q", f"{self.d}/r.git", f"{self.d}/c"], capture_output=True)
        dg.REPO = f"{self.d}/c"
        dg.HOME = os.path.join(self.d, "home"); os.makedirs(dg.HOME)
        self.T = [1_800_000_000.0]
        self.sent, self.answers, self.reads, self.mreads = [], [], [0], [0]
        self.exports = None                      # list of dicts served in turn (last one repeats), or None = fresh
        self.bus = FakeBus()
        real_git = getattr(dg, "_real_git", dg._git)
        dg._real_git = real_git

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
        if self.answers:
            return self.answers.pop(0)
        return "200", json.dumps({"lease": {"id": "LID-%d" % len(self.sent), "expires_at": ISO(self.T[0] + 1800),
                                            "price": 60}, "gap": {"id": "x", "statement": "long"}})

    def mirror(self):
        self.mreads[0] += 1
        if self.exports:
            e = self.exports.pop(0) if len(self.exports) > 1 else self.exports[0]
            return dict(e)
        return {"paused": [], "updated_at": ISO(self.T[0])}

    def ref(self, name):
        sha = dg._marker("x")
        r = dg._real_git("push", "-q", "origin", f"{sha}:refs/heads/{name}")
        assert r.returncode == 0, r.stderr

    def gate(self, bus=True):
        g = dg.Gate(send=self.send, mirror=self.mirror, bus=self.bus if bus is True else bus, clock=self.clock, sleep=self.sleep)
        return g

    def open(self):
        self.ref(f"deskgate/open/{int(self.T[0]) + 1}")
        self.T[0] += 20

    def cost(self):
        return f"desk={len(self.sent)} ls-remote={self.reads[0]} mirror={self.mreads[0]}"


class FakeBus:
    def __init__(self):
        self.stop, self.err, self.pubs, self.sts, self.fail_pub = False, False, [], [], 0

    def pub(self, ch, msg):
        if self.fail_pub > 0:
            self.fail_pub -= 1
            return False
        self.pubs.append((ch, msg)); return True

    def st(self, line):
        self.sts.append(line)

    def stopped(self):
        return True if self.err else self.stop          # same contract as Bus.stopped (error = stopped)


def case(name, ok, env, detail=""):
    RESULTS.append(ok)
    print(f"{'PASS' if ok else 'FAIL'} {name}: {detail} [{env.cost() if env else '-'}]")


def claim(g, i):
    return g.request("claim", f"L-meta-{i}")


# ---- Y1: stop ref newest, bus ctl:stop absent, bus unreachable -> nothing sent
e = Env("y1a"); bad = dg.Bus.__new__(dg.Bus)

class Down:
    def cmd(self, *a): raise OSError("bus down")
    def pub(self, *a): raise OSError("bus down")
bad.b = Down()
g = e.gate(bus=bad); e.open(); e.ref(f"deskgate/stop/{int(e.T[0])}"); e.T[0] += 1
a = claim(g, 1)
case("Y1 stop ref newest + ctl:stop absent + bus unreachable", len(e.sent) == 0, e, a)
# Y1b: the same with the bus reachable and ctl:stop absent (the one channel v1.2 obeyed) -> nothing sent
e = Env("y1b"); g = e.gate(); e.open(); e.ref(f"deskgate/stop/{int(e.T[0])}"); e.T[0] += 1
a = claim(g, 1)
case("Y1b stop ref newest + ctl:stop absent + bus up", len(e.sent) == 0, e, a)

# ---- Y16: filing/stop with no go naming it -> the gate sends nothing
e = Env("y16"); g = e.gate(); e.open(); e.ref(f"filing/stop/{int(e.T[0])}"); e.T[0] += 1
a = claim(g, 1)
case("Y16 filing/stop newest -> 0 desk requests", len(e.sent) == 0, e, a)

# ---- V5: a go lifts only the stop it names; a newer go with another epoch does not (no clock compare)
e = Env("v5"); g = e.gate(); e.open(); st = int(e.T[0]); e.ref(f"deskgate/stop/{st}"); e.ref(f"deskgate/go/{st + 999}")
e.T[0] += 1; a1 = claim(g, 1); n1 = len(e.sent)
e.ref(f"deskgate/go/{st}"); e.T[0] += 20; a2 = claim(g, 2); n2 = len(e.sent)      # lifted, but no NEW open ref yet
e.open(); a3 = claim(g, 3); n3 = len(e.sent)                                          # new open ref later than the stop
case("V5 go names the stop it lifts", (n1, n2, n3) == (0, 0, 1), e, f"{a1} | {a2} | {a3}")

# ---- Y17: NO-FILE writes deskgate/stop while the gate is open -> no request within 60 s (switch cache 15 s)
e = Env("y17"); g = e.gate(); e.open(); a1 = claim(g, 1); n1 = len(e.sent)
e.ref(f"deskgate/stop/{int(e.T[0])}"); e.T[0] += 2
sent_after = []
for i in range(2, 8):
    a = claim(g, i); e.T[0] += 9
sent_after = len(e.sent) - n1
case("Y17 NO-FILE stop while open -> 0 requests after it", n1 == 1 and sent_after == 0, e, f"first {a1}, after the stop {sent_after} sent")

# ---- Y10 / X11: stale or out-of-order pause copies
e = Env("y10"); e.exports = [{"paused": [], "updated_at": ISO(e.T[0] - 170 + 20)}]  # 170 s old when asked
g = e.gate(); e.open(); a = claim(g, 1)
case("Y10 export 170 s old says not paused -> no request", len(e.sent) == 0, e, a)
e = Env("x11"); g = e.gate(); e.open()
e.exports = [{"paused": [{"handle": HANDLE}], "updated_at": ISO(e.T[0])}, {"paused": [], "updated_at": ISO(e.T[0] - 60)}]
a1 = claim(g, 1); g._mr = (0.0, None); g._sw = (0.0, g._sw[1]); e.T[0] += 31; a2 = claim(g, 2)
case("X11 newer export paused, older CDN copy unpaused -> no request", len(e.sent) == 0, e, f"{a1} | {a2}")
# releases obey the pause too, and a release that cannot go out is kept and sent when open again
e = Env("y10r"); g = e.gate(); e.open(); e.exports = [{"paused": [{"handle": HANDLE}], "updated_at": ISO(e.T[0])}]
a1 = g.request("release", "L-meta-5", "LEASE-abc1", "pc"); n1 = len(e.sent)
e.exports = None; e.T[0] += 31; g._mr = (0.0, None)
sent_later = (g.retry_releases() if hasattr(g, "retry_releases") else 0)
n_unp = len([p for t, p in e.sent if p.startswith("release")])
if n_unp == 0:                       # HARDENING 16.1 (Lead 06:20): pause seen is a local close; a new open ref lifts it
    e.T[0] += 120                    # v1.2.4 N2: closed while any copy of the last 120 s lists us
    g.state(force=True)              # v1.2.6 F2: the open ref must come after the gate saw the listing end
    e.open(); g.retry_releases() if hasattr(g, "retry_releases") else 0
rel = [p for t, p in e.sent if p.startswith("release")]
case("Y10r release while paused: not sent, kept, sent once open again (16.1: new open ref after a pause)",
     n1 == 0 and len(rel) == 1, e, f"{a1}, sent on unpause {n_unp}, after new open ref {len(rel) - n_unp}")

# ---- Y11: bus desk-rep answer dropped -> published again; a repeated ask gets the same lease, nothing new sent
e = Env("y11"); g = e.gate(); e.open(); e.bus.fail_pub = 2
if hasattr(dg, "answer_bus"):
    a = dg.answer_bus(g, e.bus, f"claim L-meta-7 pc {e.T[0]:.0f}", t_rx=e.T[0], pause=0)
    pubs = [m for c, m in e.bus.pubs if c == "desk-rep"]
    a2 = dg.answer_bus(g, e.bus, f"claim L-meta-7 pc {e.T[0]:.0f}", t_rx=e.T[0], pause=0)
    ok = pubs == [a] and " ok " in a and a2 == a and len(e.sent) == 1
    case("Y11 dropped desk-rep is published again, re-ask reuses the lease", ok, e, f"{a} | published {len(pubs)} | re-ask {a2}")
else:
    a = claim(g, 7); a2 = claim(g, 7)
    case("Y11 dropped desk-rep is published again, re-ask reuses the lease", False, e,
         f"no retry: run().on_msg publishes desk-rep once and Bus.pub swallows the error (re-ask {a2 == a}, sent {len(e.sent)})")

# ---- Y12: bus errors -> closed, 0 desk requests
e = Env("y12"); e.bus.err = True; g = e.gate(); e.open(); a = claim(g, 1)
case("Y12 bus errors -> gate closed", len(e.sent) == 0, e, a)

# ---- unreadable refs = closed (remote gone)
e = Env("y2"); g = e.gate(); e.open(); subprocess.run(["rm", "-rf", f"{e.d}/r.git"]); e.T[0] += 20; a = claim(g, 1)
case("refs unreadable -> closed", len(e.sent) == 0, e, a)

# ---- Y19: the answer push fails once -> the request is answered on the next round, nothing new sent to the desk
e = Env("y19"); g = e.gate(bus=None); e.open()
hook = f"{e.d}/r.git/hooks/pre-receive"; flag = f"{e.d}/fail-once"
open(flag, "w").close()
open(hook, "w").write(f"#!/bin/sh\nif [ -e {flag} ]; then rm -f {flag}; echo refused >&2; exit 1; fi\nexit 0\n"); os.chmod(hook, 0o755)
os.unlink(flag); dg._real_git("push", "-q", "origin", f"{dg._marker('claim L-meta-40 cloud')}:refs/heads/gatereq/L-meta-40")
open(flag, "w").close()
rounds = [0]

def stop():
    rounds[0] += 1
    return rounds[0] > 6
dg.refs_loop(g, stop=stop, every=1)          # rounds 1 s apart (live: 3 s), so a handler thread finishes within a round
lr = dg._real_git("ls-remote", "origin", "refs/heads/lease/*", "refs/heads/gatereq/*").stdout
case("Y19 answer push fails once -> answered next round", "lease/L-meta-40" in lr and "gatereq/" not in lr and len(e.sent) <= 1, e,
     f"lease ref {'yes' if 'lease/L-meta-40' in lr else 'no'}, request ref left {'yes' if 'gatereq/' in lr else 'no'}")

# ---- status line every 60 s, in UTC
e = Env("st"); g = e.gate(); e.open()
for k in range(3):
    g.status(); e.T[0] += 60
utc = all(len(s) > 9 and s[8] == "Z" for s in e.bus.sts)
os.environ["TZ"] = "Europe/Berlin"; time.tzset()
cap = []
class Rec:
    def cmd(self, *a): cap.append(a)
rb = dg.Bus.__new__(dg.Bus); rb.b = Rec(); rb.st("req1=0 req30=0 state=off")
real_utc = time.strftime("%H:%M", time.gmtime())
os.environ["TZ"] = "UTC"; time.tzset()
case("status every 60 s in UTC", len(e.bus.sts) >= 3 and utc and cap and cap[0][3].startswith(real_utc), e,
     f"{len(e.bus.sts)} lines in 3 min, first {e.bus.sts[0] if e.bus.sts else '-'!r}, Bus.st {cap[0][3][:9] if cap else '-'!r} (UTC {real_utc})")

# ---- desk terms logged to status/gate-terms
e = Env("terms"); g = e.gate(); e.open(); a = claim(g, 9)
if hasattr(g, "push_terms"):
    g.push_terms()
dg._real_git("fetch", "-q", "origin", "status/gate-terms")
body = dg._real_git("show", "FETCH_HEAD:gate-terms.jsonl").stdout
case("desk terms logged to status/gate-terms", "expires_at" in body and "LID-1" in body and "long" not in body, e,
     f"{a}, ref {'has the terms' if 'expires_at' in body else 'missing'}")

print("N/A Y18 rival PR with empty pr_numbers: a PC-watcher filing verdict (watch.py rival_pr), the gate makes no rival decision")
n_fail = RESULTS.count(False)
print(f"{'ALL PASS' if not n_fail else f'{n_fail} FAIL'} {len(RESULTS)} cases, {os.path.basename(PATH)} sha256 "
      + subprocess.run(["sha256sum", PATH], capture_output=True, text=True).stdout.split()[0][:16])
sys.exit(1 if n_fail else 0)
