#!/usr/bin/env python3
"""test_deskgate_v1212.py <path/to/deskgate.py>: v1.2.12 (W5, Lead 11:47 UTC after the PC drill: e win_ms 1552 ms; the
last deskgate/stop push failed; red team G1). Reuses the W5 harness of test_deskgate_v121.py (fake desk, fake clock,
fake bus, local bare remote). No network, no desk host, no data host. W1-W3 and W5 fail on v1.2.11.
  W1 a re-check slower than the ceiling twice: nothing sent, answer retry, the id NOT spent (also after a restart)
  W2 slow once, fast the second time: sent exactly once
  W3 the built-in mirror cache about to expire: it is re-read BEFORE the window, never inside it
  W4 G1: _read_ctl returns (values, ok); switch_open runs in one thread at a time
  W5 push_stop_ref: a failed push is retried and read back; three failures = None (the caller prints FAIL)"""
import os, subprocess, sys, threading, time
PATH = os.path.abspath(sys.argv[1])
TEST = os.path.join(os.path.dirname(os.path.abspath(__file__)), "test_deskgate_v121.py")
src = open(TEST).read().split("# ---- Y1:")[0]
sys.argv = [TEST, PATH]
exec(compile(src, TEST, "exec"))
_case = case
case = lambda name, ok, env, detail="": _case(name, bool(ok), env, detail)   # a falsy list must count as FAIL
WIN = getattr(dg, "WIN_MAX_MS", 1500.0)


class SlowBus(FakeBus):
    """ctl() like the real Bus; the first `slow` calls take `secs` of REAL time (the window uses time.monotonic)."""
    def __init__(self, slow=0, secs=0.0):
        FakeBus.__init__(self); self.slow, self.secs, self.calls, self.inside, self.maxin = slow, secs, 0, 0, 0

    def ctl(self):
        self.calls += 1
        self.inside += 1; self.maxin = max(self.maxin, self.inside)
        try:
            if self.calls <= self.slow:
                time.sleep(self.secs)
            elif self.secs and self.slow < 0:
                time.sleep(self.secs)
            return (self.stop, False, False)
        finally:
            self.inside -= 1


def world(name, bus):
    e = Env(name); e.bus = bus; g = e.gate()
    e.T[0] += 61; e.open(); s = g.state(force=True)
    return e, g, s


def w1():
    secs = WIN / 1000 + 0.2
    e, g, s0 = world("w1", SlowBus(slow=0, secs=secs))
    e.bus.slow = 10 ** 6                              # every ctl read from now on is slow
    a = claim(g, 1)
    e.bus.slow = 0; e.bus.secs = 0.0
    g2 = e.gate()                                     # restart: is the id spent, is a request counted?
    spent = "L-meta-1" in g2.done
    case("W1 re-check over the ceiling twice: nothing sent, 'retry', the id not spent (restart too)",
         s0 == "open" and a == "lease L-meta-1 retry" and not e.sent and not spent and not g2.times, e,
         f"answer {a!r}, sent {len(e.sent)}, spent after restart {spent}, counted {len(g2.times)}")


def w2():
    secs = WIN / 1000 + 0.2
    e, g, s0 = world("w2", SlowBus(slow=0, secs=secs))
    e.bus.slow = e.bus.calls + 1                      # only the next ctl read is slow
    a = claim(g, 2)
    case("W2 slow once, fast on the second re-check: sent exactly once", a.startswith("lease L-meta-2 ok") and len(e.sent) == 1,
         e, f"answer {a!r}, sent {len(e.sent)}")


def w3():
    e = Env("w3"); e.bus = SlowBus()
    gaps = os.path.join(e.d, "gaps.json")
    json.dump({"paused": [], "updated_at": ISO(e.T[0])}, open(gaps, "w"))
    dg.MIRROR = "file://" + gaps
    g = dg.Gate(send=e.send, mirror=None, bus=e.bus, clock=e.clock, sleep=e.sleep)
    calls, forced = [], []
    real_run = dg.subprocess.run

    class Shim:
        def __getattr__(self, k):
            return getattr(subprocess, k)

        @staticmethod
        def run(a, *x, **k):
            if a and a[0] == "curl":
                calls.append(time.monotonic())
            return real_run(a, *x, **k)
    dg.subprocess = Shim()
    real_state = g.state

    def state(force=False):
        if force:
            forced.append(time.monotonic())
        return real_state(force)
    g.state = state
    try:
        # a fresh process needs a newer export before it opens: two exports 61 s apart
        g.pause_state(); e.T[0] += 31
        json.dump({"paused": [], "updated_at": ISO(e.T[0])}, open(gaps, "w")); g.pause_state()
        e.T[0] += 31; e.open(); real_state(True)
        json.dump({"paused": [], "updated_at": ISO(e.T[0])}, open(gaps, "w")); g.pause_state()
        e.T[0] += 25                                  # the cache is now 25 s old: it would expire inside a 30 s window
        json.dump({"paused": [], "updated_at": ISO(e.T[0])}, open(gaps, "w"))
        n0 = len(calls); calls.clear(); forced.clear()
        a = claim(g, 3)
    finally:
        dg.subprocess = subprocess
    inside = [c for c in calls if forced and c >= forced[-1]]
    case("W3 mirror copy 25 s old: re-read BEFORE the window, no data-host read inside it",
         a.startswith("lease L-meta-3 ok") and calls and forced and calls[0] < forced[-1] and not inside, e,
         f"answer {a!r}, curl reads {len(calls)} (first {'before' if calls and forced and calls[0] < forced[-1] else 'NOT before'} "
         f"the forced re-check), inside the window {len(inside)}")


def w4():
    e, g, s0 = world("w4", SlowBus(slow=-1, secs=0.3))
    r = g._read_ctl()
    shape = isinstance(r, tuple) and len(r) == 2 and isinstance(r[0], tuple) and r[1] is True
    e.bus.calls = 0; e.bus.maxin = 0
    ts = [threading.Thread(target=g.switch_open, kwargs={"force": True}) for _ in range(4)]
    [t.start() for t in ts]; [t.join() for t in ts]
    case("W4 G1: _read_ctl returns (values, ok); switch_open runs in one thread at a time",
         shape and e.bus.maxin == 1 and e.bus.calls == 4, e, f"read {r}, max reads at once {e.bus.maxin} of {e.bus.calls}")


def w5():
    e = Env("w5")
    if not hasattr(dg, "push_stop_ref"):
        case("W5 push_stop_ref retries and reads back", False, e, "no push_stop_ref in this gate"); return
    real = dg._git
    fails = [1]

    def flaky(*a, **k):
        if a and a[0] == "push" and fails[0] > 0:
            fails[0] -= 1
            return subprocess.CompletedProcess(a, 20, "", "error: failed to push some refs")
        return real(*a, **k)
    dg._git = flaky
    try:
        ref1 = dg.push_stop_ref("t", sleep=lambda s: None)
        fails[0] = 99
        ref2 = dg.push_stop_ref("t", sleep=lambda s: None)
    finally:
        dg._git = real
    ls = dg._real_git("ls-remote", "origin", "refs/heads/deskgate/stop/*").stdout
    case("W5 push_stop_ref: one failed push retried and read back; three failures = None",
         bool(ref1) and ref1 in ls and ref2 is None, e, f"after one failure {ref1}, after three {ref2}")


for fn in (w1, w2, w3, w4, w5):
    try:
        fn()
    except Exception as x:
        RESULTS.append(False); print(f"FAIL {fn.__name__}: error {type(x).__name__}: {str(x)[:100]}")
n_fail = RESULTS.count(False)
print(f"{'ALL PASS' if not n_fail else f'{n_fail} FAIL'} {len(RESULTS)} cases, {os.path.basename(PATH)} sha256 "
      + subprocess.run(["sha256sum", PATH], capture_output=True, text=True).stdout.split()[0][:16])
sys.exit(1 if n_fail else 0)
