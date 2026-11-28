#!/usr/bin/env python3
"""test_deskgate_v127.py <path/to/deskgate.py>: the status op (status.json, Lead 07:02). Reuses the W5 harness of
test_deskgate_v121.py (fake desk, fake clock, fake bus, local bare remote). No network, no desk host, no data host.
Every case fails on v1.2.6 (no status op); S1 shows the op is dark by default."""
import inspect, json, os, subprocess, sys, threading, time
PATH = os.path.abspath(sys.argv[1])
TEST = os.path.join(os.path.dirname(os.path.abspath(__file__)), "test_deskgate_v121.py")
src = open(TEST).read().split("# ---- Y1:")[0]
sys.argv = [TEST, PATH]
exec(compile(src, TEST, "exec"))
ACC = {"submissions": {"proofs": {"accepting": True, "retry_after_s": 0}}, "updated_at": "x"}
NOT = {"submissions": {"proofs": {"accepting": False, "retry_after_s": 300}}, "updated_at": "y"}


def run(fn):
    try:
        fn()
    except Exception as x:
        RESULTS.append(False); print(f"FAIL {fn.__name__}: no status op or error ({type(x).__name__}: {str(x)[:70]}) [-]")


def fresh(e):
    st = {"paused": False}

    def m():
        e.mreads[0] += 1
        return {"paused": [{"handle": HANDLE}] if st["paused"] else [], "updated_at": ISO(e.T[0] - 50)}
    e.mirror = m
    return st


def world(name, on=True):
    e = Env(name); st = fresh(e)
    dg.STATUS_ON = on
    g = e.gate(); e.sf, e.sans = [], []

    def sfetch(url, etag, lastmod):
        e.sf.append((e.T[0], url, etag, lastmod))
        return e.sans.pop(0) if e.sans else ("200", json.dumps(ACC), '"S1"', None)
    g.sfetch = sfetch
    g.smono = e.clock                      # v1.2.10: the status interval's monotonic clock follows the fake clock here
    e.T[0] += 61; e.ref(f"deskgate/open/{int(e.T[0])}"); e.T[0] += 1; g.state(force=True)
    return e, g, st


def tk(g):
    if hasattr(g, "op_state"):
        g.status()                         # v1.2.9: as run() does, the status line (and its ref/bus read) comes first
    return g.status_tick()


def site(e):
    if dg._real_git("fetch", "-q", "origin", "status/site").returncode:
        return None, None
    return dg._real_git("show", "FETCH_HEAD:status.json").stdout, json.loads(dg._real_git("show", "FETCH_HEAD:fetched.json").stdout or "{}")


def s1():
    e, g, st = world("s1", on=False); r = tk(g)
    case("S1 status op OFF by default -> 0 fetches", len(e.sf) == 0 and r == "off", e, f"tick {r}")


def s2():
    out = []
    for nm in ("deskgate/stop", "filing/stop", "ctl:stop"):
        e, g, st = world("s2" + nm.replace("/", "_").replace(":", "_"))
        if nm == "ctl:stop":
            e.bus.stop = True
        else:
            e.ref(f"{nm}/{int(e.T[0]) + 99}")
        e.T[0] += 1; gs = g.state(force=True); n30 = g.counts()[1]; r = tk(g)
        body, meta = site(e)
        logl = [json.loads(l) for l in open(os.path.join(dg.HOME, "deskgate.log")).read().splitlines()]
        ok = (gs != "open" and len(e.sf) == 1 and g.counts()[1] == n30 + 1 and body and json.loads(body) == ACC
              and meta.get("http") == "200" and meta.get("epoch") and any(l.get("op") == "status" for l in logl))
        case(f"S2 claims closed by {nm} -> status still read, counted, logged, on status/site", ok, e,
             f"gate {gs.split(':')[0]}, tick {r}, ref {'status.json+fetched.json' if body else 'missing'}")


def s3():
    e, g, st = world("s3"); st["paused"] = True; g.state(force=True); st["paused"] = False; e.T[0] += 60
    r1 = tk(g); e.T[0] += 70; r2 = tk(g)
    case("S3 a copy of the last 120 s lists us -> no read; 130 s later -> read", len(e.sf) == 1 and r1 == "paused", e,
         f"after 60 s {r1}, after 130 s {r2}")


def s4():
    e, g, st = world("s4"); e.answers = [("429", "{}")]; a = claim(g, 1); e.T[0] += 61; r1 = tk(g)
    g2 = e.gate(); g2.sfetch = g.sfetch; e.T[0] += 61; r2 = tk(g2)
    e.ref(f"deskgate/open/{int(e.T[0]) + 1}"); e.T[0] += 1; g2.state(force=True); r3 = tk(g2)
    case("S4 local close by a 429 -> no status read (also after a restart) until a new open ref", len(e.sf) == 1
         and r1 == "hostclosed" and r2 == "hostclosed", e, f"{a}, tick {r1}, restart {r2}, new open {r3}")


def s5():
    for code in ("401", "403", "429", "503"):
        e, g, st = world("s5" + code); e.sans = [(code, "x", None, None)]; r = tk(g); a = claim(g, 2)
        case(f"S5 status {code} -> local close, next claim not sent", len(e.sent) == 0 and a.endswith(" closed") and bool(g.closed_at),
             e, f"tick {r}, claim {a}")


def s6():
    for code in ("404", "301"):
        e, g, st = world("s6" + code); e.sans = [(code, "", None, None)]; r = tk(g); a = claim(g, 3); e.T[0] += 61; r2 = tk(g)
        gone = any("STATUS-GONE" in m for c, m in e.bus.pubs)
        case(f"S6 status {code} -> STATUS-GONE, op stopped, claims unaffected", " ok " in a and gone and r2 == "gone"
             and len(e.sf) == 1, e, f"tick {r}, claim {a}, next {r2}")


def s7():
    e, g, st = world("s7"); tk(g); e.T[0] += 30; r1 = tk(g)
    e.sans = [("304", "", '"S1"', None)]; e.T[0] += 31; r2 = tk(g); body, meta = site(e)
    case("S7 at most one read per 60 s, conditional (If-None-Match), 304 keeps the copy", len(e.sf) == 2 and r1 == "early"
         and e.sf[1][2] == '"S1"' and meta.get("http") == "304" and body and json.loads(body) == ACC, e, f"30 s {r1}, 61 s {r2}")


def s8():
    e = Env("s8"); fresh(e); dg.STATUS_ON = True; g = e.gate(); g.smono = e.clock; g.sfetch = lambda *a: (e.sf.append(a), ("200", "{}", None, None))[1]
    e.sf = []; e.T[0] += 30; r1 = tk(g); e.T[0] += 31; tk(g)
    g2 = e.gate(); g2.smono = e.clock; g2.sfetch = g.sfetch; e.T[0] += 30; r2 = tk(g2); e.T[0] += 31; r3 = tk(g2)
    case("S8 none in the first 60 s of a process; persisted last read across a restart", len(e.sf) == 2 and r1 == "early"
         and r2 == "early", e, f"start+30 s {r1}, restart+30 s {r2}, restart+61 s {r3}")


def s9():
    e, g, st = world("s9"); done = {}

    def slow(url, etag, lastmod):
        e.sf.append((e.T[0], url))
        th = threading.Thread(target=lambda: done.update(a=claim(g, 31))); th.start(); th.join(3.0)
        done["during"] = "a" in done
        return "200", json.dumps(ACC), None, None
    g.sfetch = slow; r = tk(g)
    e2, g2, st2 = world("s9b"); g2.claims_waiting = 4; r2 = tk(g2); g2.claims_waiting = 0
    case("S9 claims first: a claim during the GET is answered, no read while claims wait",
         done.get("during") is True and len(e2.sf) == 0, e, f"claim {done.get('a', 'blocked')}, while waiting {r2}")


def s10():
    e, g, st = world("s10"); e.sans = [("200", json.dumps(NOT), None, None), ("200", json.dumps(NOT), None, None),
                                        ("200", json.dumps(ACC), None, None)]
    tk(g); a = claim(g, 5); e.T[0] += 61; tk(g); e.T[0] += 61; tk(g)
    al = [m for c, m in e.bus.pubs if "SITE-" in m]
    case("S10 SITE-NOT-ACCEPTING once, SITE-ACCEPTING on return; claims unchanged by the content",
         len(al) == 2 and al[0].startswith("SITE-NOT-ACCEPTING") and al[1] == "SITE-ACCEPTING" and " ok " in a, e, f"alerts {al}, claim {a}")


def s11():
    e = Env("s11"); g = e.gate(); cmds = []; real_run = dg.subprocess.run

    def run_(cmd, *a, **k):
        if cmd and cmd[0] == "curl":
            cmds.append(list(cmd)); return subprocess.CompletedProcess(cmd, 0, "{}\n200", "")
        return real_run(cmd, *a, **k)
    ip = dg.desk_ip; dg.desk_ip = lambda: "127.0.0.1"; dg.subprocess.run = run_
    dg.STATUS_ON = True; g.t0 -= 100
    try:
        g.mirror = lambda: {"paused": [], "updated_at": ISO(e.T[0])}; e.T[0] += 5; g.pause_state()
        g.sfetch = None; r = tk(g)
    finally:
        dg.subprocess.run = real_run; dg.desk_ip = ip
    c = cmds[0] if cmds else []
    bad = [x for x in c if x in ("-L", "--location", "-b", "--cookie", "-c", "--cookie-jar")] + \
          [x for x in c if "?" in x or "handle" in x.lower() or "model" in x.lower() or HANDLE in x]
    ok = bool(c) and "--max-redirs" in c and c[c.index("--max-redirs") + 1] == "0" and not bad and c[-1].endswith("/status.json")
    case("S11 curl: no redirect, no query, no cookie, no handle/model, URL /status.json", ok, e, f"tick {r}, url {c[-1] if c else '-'}")


def s12():
    src_run = inspect.getsource(dg.run)
    ok = "status_tick" in src_run or "status_bg" in src_run      # v1.2.8 X6: via its own thread (status_bg)
    case("S12 run() calls status_tick", ok, None, "yes" if ok else "no")


for fn in (s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12):
    run(fn)
n_fail = RESULTS.count(False)
print(f"{'ALL PASS' if not n_fail else f'{n_fail} FAIL'} {len(RESULTS)} cases, {os.path.basename(PATH)} sha256 "
      + subprocess.run(["sha256sum", PATH], capture_output=True, text=True).stdout.split()[0][:16])
sys.exit(1 if n_fail else 0)
