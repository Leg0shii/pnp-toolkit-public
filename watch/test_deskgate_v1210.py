#!/usr/bin/env python3
"""test_deskgate_v1210.py <path/to/deskgate.py>: red team attack_v129b holes in the status op, with a REAL-time clock
kept apart from the gate's wall clock: (1) a wall jump must not shorten the 60 s interval, (2) a GET that raises
(curl TimeoutExpired) still spends the interval and alerts STATUS-OP-ERROR once per 5 min. (A crash + restart needs no
case: the restarted gate never reads in its first 60 s, and v1.2.10 also persists the time before the GET.) Reuses the W5 harness of test_deskgate_v121.py. No network."""
import json, os, subprocess, sys
PATH = os.path.abspath(sys.argv[1])
TEST = os.path.join(os.path.dirname(os.path.abspath(__file__)), "test_deskgate_v121.py")
src = open(TEST).read().split("# ---- Y1:")[0]
sys.argv = [TEST, PATH]
exec(compile(src, TEST, "exec"))
dg.STATUS_ON = True


def world(name, raise_on=()):
    e = Env(name); u = [e.T[0] - 60]; real = [0.0]; gets = []; calls = [0]

    def m():
        u[0] += 5
        return {"paused": [], "updated_at": ISO(u[0])}
    e.mirror = m
    g = e.gate()
    g.smono = lambda: real[0]                       # the real monotonic clock, apart from the wall clock

    def sf(url, etag, lm):
        gets.append(real[0]); calls[0] += 1
        if calls[0] in raise_on:
            raise subprocess.TimeoutExpired("curl", 45)
        return ("200", '{"submissions": {}}', '"S1"', None)
    g.sfetch = sf
    e.open(); g.state(force=True)
    return e, g, gets, real


def loop(e, g, real, n, jump_at=None, jump=0):
    out = []
    for i in range(n):
        e.T[0] += 15; real[0] += 15
        if i == jump_at:
            e.T[0] += jump
        g.status()
        try:
            out.append(g.status_tick())
        except Exception as x:
            out.append("raised " + type(x).__name__)
    return out


e, g, gets, real = world("t1"); loop(e, g, real, 30, jump_at=9, jump=50)
gaps = [round(b - a) for a, b in zip(gets, gets[1:])]
case("T1 wall clock jumps +50 s -> status GETs never under 60 s apart in real time", gaps and min(gaps) >= 60, e,
     f"{len(gets)} GETs, real gaps {gaps}")
e, g, gets, real = world("t2", raise_on=(2, 3, 4)); res = loop(e, g, real, 30)
gaps = [round(b - a) for a, b in zip(gets, gets[1:])]
al = [m for c, m in e.bus.pubs if "STATUS-OP-ERROR" in m]
case("T2 GET raises TimeoutExpired 3 times -> next GET >= 60 s later, one STATUS-OP-ERROR in 5 min", gaps and min(gaps) >= 60
     and len(al) == 1 and not any(str(r).startswith("raised") for r in res), e, f"real gaps {gaps}, alerts {len(al)}, raised "
     f"{sum(1 for r in res if str(r).startswith('raised'))}")
n_fail = RESULTS.count(False)
print(f"{'ALL PASS' if not n_fail else f'{n_fail} FAIL'} {len(RESULTS)} cases, {os.path.basename(PATH)} sha256 "
      + subprocess.run(["sha256sum", PATH], capture_output=True, text=True).stdout.split()[0][:16])
sys.exit(1 if n_fail else 0)
