#!/usr/bin/env python3
"""test_deskgate_v129.py <path/to/deskgate.py>: bus command budget (Lead 07:16, free plan: 694 commands an hour for the
whole team). A counting fake bus, one idle hour of the daemon's main loop (status line every 15 s, ops every 60 s), with
the status and rules ops enabled. Prints control reads and total gate commands an hour, open and closed.
Pass: control reads (ctl:stop, ctl:nostatus, ctl:norules) at most 121 an hour open (the v1.2.6 ctl:stop rate) and 61 closed,
the status line at most once a minute when nothing changes,
both kill keys still effective, and a bus error still counts as all set."""
import json, os, subprocess, sys
from collections import Counter
PATH = os.path.abspath(sys.argv[1])
TEST = os.path.join(os.path.dirname(os.path.abspath(__file__)), "test_deskgate_v121.py")
src = open(TEST).read().split("# ---- Y1:")[0]
sys.argv = [TEST, PATH]
exec(compile(src, TEST, "exec"))
JOIN = "JOIN THE DESK\n" + "One request every few seconds at most.\n" * 10


class CountBus:
    def __init__(self):
        self.n, self.keys, self.err = Counter(), {}, False

    def _chk(self):
        if self.err:
            raise OSError("bus down")

    def pub(self, ch, msg):
        self.n["PUBLISH"] += 1; return True

    def st(self, line):
        self.n["HSET"] += 1

    def stopped(self):
        self.n["GET ctl:stop"] += 1
        try:
            self._chk()
        except OSError:
            return True
        return bool(self.keys.get("ctl:stop"))

    def key(self, name):
        self.n["GET " + name] += 1; self._chk(); return bool(self.keys.get(name))

    def ctl(self):
        self.n["MGET"] += 1
        try:
            self._chk()
        except OSError:
            return (True, True, True)
        return tuple(bool(self.keys.get(k)) for k in ("ctl:stop", "ctl:nostatus", "ctl:norules"))


def hour(name, closed=False, keys=None):
    e = Env(name); e.bus = CountBus(); e.bus.keys = dict(keys or {})
    for a in ("STATUS_ON", "RULES_ON"):
        if hasattr(dg, a):
            setattr(dg, a, True)
    e.mirror = lambda: {"paused": [], "updated_at": ISO(e.T[0] - 50)}
    try:
        g = dg.Gate(send=e.send, mirror=e.mirror, bus=e.bus, clock=e.clock, sleep=e.sleep,
                    fetch=lambda u, a, b: ("304", "", None, None))
    except TypeError:
        g = dg.Gate(send=e.send, mirror=e.mirror, bus=e.bus, clock=e.clock, sleep=e.sleep)
    e.sf = []
    g.sfetch = lambda u, a, b: (e.sf.append(e.T[0]), ("304", "", None, None))[1]
    g.smono = e.clock                      # v1.2.10: monotonic status interval follows the fake clock in this harness
    e.T[0] += 61; e.ref(f"deskgate/open/{int(e.T[0])}")
    if closed:
        e.ref(f"deskgate/stop/{int(e.T[0]) + 5}")
    e.T[0] += 1; g.status()
    e.bus.n.clear()
    for k in range(240):                              # run(): status every 15 s, ops every 4th tick
        g.status()
        if k % 4 == 0:
            for op in ("push_terms", "retry_releases", "rules_tick", "status_tick"):
                if hasattr(g, op):
                    getattr(g, op)()
        e.T[0] += 15
    c = e.bus.n
    ctl = sum(v for k, v in c.items() if k.startswith("GET ") or k == "MGET")
    return e, g, ctl, sum(c.values()), dict(c)


e, g, ctl, tot, det = hour("idle-open")
case("B1 idle hour, gate open, both ops on: control reads <= 121 (v1.2.6 ctl:stop alone), status line <= 61", ctl <= 121
     and det.get("HSET", 0) <= 61, e,
     f"control reads {ctl}/h, total gate commands {tot}/h {det}, status GETs {len(e.sf)}")
e2, g2, ctl2, tot2, det2 = hour("idle-closed", closed=True)
case("B2 idle hour, gate closed by a stop ref, both ops on: control reads <= 61 (one a minute), status line <= 61",
     ctl2 <= 61 and det2.get("HSET", 0) <= 61, e2,
     f"control reads {ctl2}/h, total {tot2}/h {det2}, status GETs {len(e2.sf)}")
e3, g3, ctl3, tot3, det3 = hour("killed", keys={"ctl:nostatus": "1", "ctl:norules": "1"})
case("B3 both kill keys set: 0 status GETs in the hour, status line says nostatus", len(e3.sf) == 0
     and "status=nostatus" in g3.status(), e3, f"status GETs {len(e3.sf)}, line {g3.status()[10:]}")
e4 = Env("buserr"); e4.bus = CountBus(); e4.mirror = lambda: {"paused": [], "updated_at": ISO(e4.T[0] - 50)}
g4 = e4.gate(bus=e4.bus); g4.sfetch = lambda u, a, b: ("200", "{}", None, None)
e4.T[0] += 61; e4.ref(f"deskgate/open/{int(e4.T[0])}"); e4.T[0] += 1; e4.bus.err = True; g4.state(force=True); e4.T[0] += 1
r = g4.status_tick() if hasattr(g4, "status_tick") else "-"; a = claim(g4, 1)
case("B4 bus error -> claims closed, status op does not run", r == "nostatus" and a.endswith(" closed") and len(e4.sent) == 0, e4,
     f"status {r}, claim {a}")
n_fail = RESULTS.count(False)
print(f"{'ALL PASS' if not n_fail else f'{n_fail} FAIL'} {len(RESULTS)} cases, {os.path.basename(PATH)} sha256 "
      + subprocess.run(["sha256sum", PATH], capture_output=True, text=True).stdout.split()[0][:16])
sys.exit(1 if n_fail else 0)
