#!/usr/bin/env python3
"""test_deskgate_v128.py <path/to/deskgate.py>: remote kill keys ctl:nostatus / ctl:norules (Lead 07:12, red team X3)
and X6 (status op off the main loop). Reuses the W5 harness of test_deskgate_v121.py. No network, no desk, no data host.
[regression] = passes on v1.2.7 too."""
import json, os, subprocess, sys, threading, time
PATH = os.path.abspath(sys.argv[1])
TEST = os.path.join(os.path.dirname(os.path.abspath(__file__)), "test_deskgate_v121.py")
src = open(TEST).read().split("# ---- Y1:")[0]
sys.argv = [TEST, PATH]
exec(compile(src, TEST, "exec"))
JOIN = "JOIN THE DESK\n" + "One request every few seconds at most.\n" * 10


class KeyBus(FakeBus):
    def __init__(self):
        super().__init__(); self.keys, self.kerr, self.kreads = {}, False, 0

    def key(self, name):
        self.kreads += 1
        if self.kerr:
            raise OSError("bus down")
        return bool(self.keys.get(name))


def run(fn):
    try:
        fn()
    except Exception as x:
        RESULTS.append(False); print(f"FAIL {fn.__name__}: error ({type(x).__name__}: {str(x)[:80]}) [-]")


def world(name):
    e = Env(name); e.bus = KeyBus(); dg.STATUS_ON = True; dg.RULES_ON = True
    e.mirror = lambda: (e.mreads.__setitem__(0, e.mreads[0] + 1), {"paused": [], "updated_at": ISO(e.T[0] - 50)})[1]
    e.sf, e.rf = [], []
    try:
        g = dg.Gate(send=e.send, mirror=e.mirror, bus=e.bus, clock=e.clock, sleep=e.sleep,
                    fetch=lambda u, a, b: (e.rf.append(e.T[0]), ("200", JOIN, None, None))[1])
    except TypeError:
        g = e.gate()
    g.sfetch = lambda u, a, b: (e.sf.append(e.T[0]), ("200", json.dumps({"submissions": {}}), None, None))[1]
    g.smono = e.clock                      # v1.2.10: monotonic status interval follows the fake clock in this harness
    e.T[0] += 61; e.ref(f"deskgate/open/{int(e.T[0])}"); e.T[0] += 1; g.state(force=True)
    return e, g


def k1():
    e, g = world("k1"); e.bus.keys["ctl:nostatus"] = "1"; e.T[0] += 16; g.status(); r1 = g.status_tick(); n1 = len(e.sf)
    del e.bus.keys["ctl:nostatus"]; e.T[0] += 61; g.status(); r2 = g.status_tick()   # v1.2.9: main loop reads, ticks use the cache
    case("K1 ctl:nostatus set -> 0 status GETs; cleared -> next tick (<= 15 s cache) fetches", n1 == 0 and len(e.sf) == 1, e,
         f"set {r1}, cleared {r2}")


def k2():
    e, g = world("k2"); e.bus.kerr = True; e.T[0] += 16; g.status(); r1 = g.status_tick(); r2 = g.rules_tick()
    case("K2 bus error -> 0 status and 0 rules GETs", len(e.sf) == 0 and len(e.rf) == 0, e, f"status {r1}, rules {r2}")


def k3():
    e, g = world("k3"); e.bus.keys["ctl:norules"] = "1"; e.T[0] += 16; g.status(); r1 = g.rules_tick(); n1 = len(e.rf)
    del e.bus.keys["ctl:norules"]; e.T[0] += 16; g.status(); r2 = g.rules_tick()
    case("K3 ctl:norules set -> 0 rules GETs; cleared -> next tick fetches", n1 == 0 and len(e.rf) == 1, e, f"set {r1}, cleared {r2}")


def k4():
    e, g = world("k4"); e.bus.keys.update({"ctl:nostatus": "1", "ctl:norules": "1"})
    a = claim(g, 1); e.T[0] += 20; b = claim(g, 2)
    # v1.2.9: the keys ride the ctl:stop read (one MGET), so a bus error now closes claims too (as ctl:stop always did)
    case("K4 [regression] claims unaffected by the values of both kill keys", " ok " in a and " ok " in b, e, f"{a} | {b}")


def k5():
    e, g = world("k5"); lines = []
    for keys in ({}, {"ctl:nostatus": "1", "ctl:norules": "1"}):
        e.bus.keys = dict(keys); e.T[0] += 61; lines.append(g.status())
    ok = "status=on rules=on" in lines[0] and "status=nostatus rules=norules" in lines[1]
    case("K5 status line shows status=on|off|nostatus rules=on|off|norules", ok, e, " / ".join(l[10:] for l in lines))


def k6():
    e, g = world("k6"); started = threading.Event(); release = threading.Event()

    def slow(u, a, b):
        e.sf.append(e.T[0]); started.set(); release.wait(5); return "200", "{}", None, None
    g.sfetch = slow
    t0 = time.monotonic()
    if hasattr(g, "status_bg"):
        g.status_bg(); started.wait(2); again = g.status_bg()
    else:
        th = threading.Thread(target=g.status_tick); th.start(); started.wait(2); again = None
    dt = time.monotonic() - t0; release.set(); time.sleep(0.3)
    case("X6 the status GET runs off the main loop (main loop free), one at a time", dt < 1.0 and again is False
         and len(e.sf) == 1, e, f"main loop blocked {dt:.2f} s, second start {again}")


for fn in (k1, k2, k3, k4, k5, k6):
    run(fn)
n_fail = RESULTS.count(False)
print(f"{'ALL PASS' if not n_fail else f'{n_fail} FAIL'} {len(RESULTS)} cases, {os.path.basename(PATH)} sha256 "
      + subprocess.run(["sha256sum", PATH], capture_output=True, text=True).stdout.split()[0][:16])
sys.exit(1 if n_fail else 0)
