#!/usr/bin/env python3
"""test_deskgate_v1211.py <path/to/deskgate.py>: ctl:stop as a latch (W5, Lead 10:15 UTC, live stub drill finding D3 b).
K1 fails on v1.2.10 (deleting ctl:stop reopened the gate on the same open ref). Reuses the W5 harness of
test_deskgate_v121.py (fake desk, fake clock, fake bus, local bare remote). No network, no desk host, no data host."""
import os, subprocess, sys
PATH = os.path.abspath(sys.argv[1])
TEST = os.path.join(os.path.dirname(os.path.abspath(__file__)), "test_deskgate_v121.py")
src = open(TEST).read().split("# ---- Y1:")[0]
sys.argv = [TEST, PATH]
exec(compile(src, TEST, "exec"))


class CtlBus(FakeBus):
    """ctl() like the real Bus: (stop, nostatus, norules); err = the read raises."""
    def ctl(self):
        if self.err:
            raise OSError("bus down")
        return (self.stop, False, False)


def world(name):
    e = Env(name); e.bus = CtlBus(); g = e.gate()
    e.T[0] += 61; e.open(); g.state(force=True)
    return e, g


def st(e, g, dt=16):
    e.T[0] += dt
    return g.state(force=True)


def k1():
    e, g = world("k1"); s0 = g.state(force=True)
    e.bus.stop = True; s1 = st(e, g); e.bus.stop = False; s2 = st(e, g); s3 = st(e, g, 60)
    e.open(); s4 = st(e, g)
    case("K1 ctl:stop while open closes; deleting it does NOT reopen; a NEW open ref does",
         s0 == "open" and s1 != "open" and s2 != "open" and s3 != "open" and s4 == "open", e,
         f"open {s0}, stop {s1}, deleted {s2}, +60 s {s3}, new open {s4}")


def k2():
    e, g = world("k2"); s0 = g.state(force=True)
    e.bus.err = True; s1 = st(e, g); e.bus.err = False; s2 = st(e, g)
    case("K2 a bus error closes (fail closed) but burns nothing: the same open ref reopens when the bus is back",
         s0 == "open" and s1 != "open" and s2 == "open", e, f"open {s0}, bus error {s1}, bus back {s2}")


def k3():
    e, g = world("k3"); e.bus.stop = True; st(e, g)
    e.open(); s1 = st(e, g); e.bus.stop = False; s2 = st(e, g)
    e.open(); s3 = st(e, g)
    case("K3 an open ref pushed WHILE ctl:stop is set is burned too; only one pushed after the delete opens",
         s1 != "open" and s2 != "open" and s3 == "open", e, f"open ref under stop {s1}, delete {s2}, new open {s3}")


def k4():
    e = Env("k4"); e.bus = CtlBus(); e.bus.stop = True; g = e.gate(); e.T[0] += 61
    s0 = st(e, g); e.bus.stop = False; s1 = st(e, g); e.open(); s2 = st(e, g)
    case("K4 CLAIMS-ON lift order (delete ctl:stop, then push ONE open ref) opens", s0 != "open" and s1 != "open" and s2 == "open",
         e, f"stopped {s0}, deleted {s1}, open ref {s2}")


def k5():
    e, g = world("k5"); e.bus.stop = True; st(e, g)
    g2 = e.gate(); e.bus.stop = False; s1 = st(e, g2)
    lines = [l for l in open(os.path.join(dg.HOME, "deskgate.log")).read().splitlines()] if os.path.exists(os.path.join(dg.HOME, "deskgate.log")) else []
    case("K5 restart after a ctl:stop: still closed until a new open ref (start burns as before)", s1 != "open", e, f"restart+delete {s1}")


for fn in (k1, k2, k3, k4, k5):
    try:
        fn()
    except Exception as x:
        RESULTS.append(False); print(f"FAIL {fn.__name__}: error {type(x).__name__}: {str(x)[:80]}")
n_fail = RESULTS.count(False)
print(f"{'ALL PASS' if not n_fail else f'{n_fail} FAIL'} {len(RESULTS)} cases, {os.path.basename(PATH)} sha256 "
      + subprocess.run(["sha256sum", PATH], capture_output=True, text=True).stdout.split()[0][:16])
sys.exit(1 if n_fail else 0)
