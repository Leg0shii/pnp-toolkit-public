#!/usr/bin/env python3
"""test_deskgate_g.py <path/to/deskgate.py>: the red team's G1-G6 (team/redteam/REVIEW-0615.md section 2) and the Lead's
ONE STOP/GO RULE (team/HARDENING.md 16.1) as replay cases. Reuses the W5 harness of test_deskgate_v121.py (fake desk,
fake clock, fake bus, local bare remote). No network, no desk host, no data host. FAIL = a request leaves while a
channel says no, a false STOP, or a second send."""
import json, os, subprocess, sys, time
PATH = os.path.abspath(sys.argv[1])
TEST = os.path.join(os.path.dirname(os.path.abspath(__file__)), "test_deskgate_v121.py")
src = open(TEST).read().split("# ---- Y1:")[0]
sys.argv = [TEST, PATH]
exec(compile(src, TEST, "exec"))


def ok_or(fn, name):
    try:
        fn()
    except Exception as x:
        RESULTS.append(False); print(f"FAIL {name}: error {type(x).__name__}: {str(x)[:80]} [-]")


def fresh(e, skew=0.0):
    """mirror: a current export, as the data host serves it about 50 s after updated_at; skew = real - PC clock."""
    st = {"frozen": None, "paused": False}

    def m():
        e.mreads[0] += 1
        u = st["frozen"] if st["frozen"] is not None else (e.T[0] + skew - 50)
        return {"paused": [{"handle": HANDLE}] if st["paused"] else [], "updated_at": ISO(u)}
    e.mirror = m
    return st


# ---- G1 / 16.1: one stop/go rule
def g1():
    out = []
    for nm, refs, want in [
            ("go 200 > stop 100 -> open", ["filing/stop/100", "filing/go/200"], 1),
            ("tie stop 300 = go 300 -> halted", ["filing/stop/300", "filing/go/300"], 0),
            ("go name not digits ignored -> halted", ["filing/stop/5", "filing/go/now"], 0),
            ("today's refs: filing stop<go, two deskgate stops, open from next_ref_epoch -> open",
             ["filing/stop/1795756420", "filing/go/1795756649", "deskgate/stop/1795724277", "deskgate/stop/1795730348"], 1)]:
        e = Env("g1" + str(len(out))); fresh(e); g = e.gate(); e.T[0] += 20
        for r in refs:
            e.ref(r)
        if "today" in nm:
            e.ref("deskgate/open/1795756650")                       # next_ref_epoch: above every stop and go
        else:
            e.ref(f"deskgate/open/{int(e.T[0])}")
        e.T[0] += 20; a = claim(g, 1)
        out.append(len(e.sent) == want)
        case(f"G1 16.1 {nm}", len(e.sent) == want, e, a)
    # deskgate stop above the open ref -> halted; a newer open (next_ref_epoch) lifts it
    e = Env("g1d"); fresh(e); g = e.gate(); e.T[0] += 20; n0 = int(e.T[0])
    e.ref(f"deskgate/open/{n0}"); e.ref(f"deskgate/stop/{n0 + 1}"); e.T[0] += 20; a1 = claim(g, 1); n1 = len(e.sent)
    e.ref(f"deskgate/open/{n0 + 2}"); e.T[0] += 20; a2 = claim(g, 2)
    case("G1 16.1 deskgate stop >= open halts, a newer open lifts it", (n1, len(e.sent)) == (0, 1), e, f"{a1} | {a2}")
    # a local close (429) is lifted only by an open ref not seen at the close, never by a restart
    e = Env("g1e"); fresh(e); g = e.gate(); e.T[0] += 20; e.ref(f"deskgate/open/{int(e.T[0]) + 99999}"); e.T[0] += 20
    e.answers = [("429", json.dumps({"error": "too many requests"}))]
    a1 = claim(g, 1); e.T[0] += 30; a2 = claim(g, 2)
    g2 = e.gate(); e.T[0] += 30; a3 = claim(g2, 3); n3 = len(e.sent)
    e.ref(f"deskgate/open/{int(e.T[0]) + 100000}"); e.T[0] += 20; a4 = claim(g2, 4)
    case("G1 16.1 local close: old open ref (higher number) or restart never lifts, a new one does",
         (n3, len(e.sent)) == (1, 2), e, f"{a1} | {a2} | restart {a3} | new open {a4}")


# ---- G2: clock skew, age as seen locally
def g2():
    e = Env("g2a"); st = fresh(e, skew=300.0); g = e.gate(); e.T[0] += 60; e.open(); a1 = claim(g, 1); n1 = len(e.sent)
    st["frozen"] = e.T[0] + 300 - 50; e.T[0] += 360; a2 = claim(g, 2)
    case("G2 PC clock 300 s slow, export frozen 6 min -> closed", len(e.sent) == n1 and a2.endswith(" closed"), e,
         f"{a1} | after 6 min {a2}")
    e = Env("g2c"); st = fresh(e, skew=100.0); g = e.gate(); e.T[0] += 60; e.open(); a1 = claim(g, 1); n1 = len(e.sent)
    st["frozen"] = e.T[0] + 100 - 50; e.T[0] += 360; a2 = claim(g, 2)
    case("G2 PC clock 100 s slow: open, then export frozen 6 min -> closed", n1 == 1 and len(e.sent) == 1, e, f"{a1} | after 6 min {a2}")
    e = Env("g2b"); fresh(e, skew=-80.0); g = e.gate(); e.T[0] += 60; e.open(); a = claim(g, 1)
    case("G2 PC clock 80 s fast, fresh exports (50 s after updated_at) -> open", len(e.sent) == 1, e, a)


# ---- G3: a future-dated export must not mask a pause
def g3():
    e = Env("g3a"); e.exports = [{"paused": [], "updated_at": ISO(e.T[0] + 3600)}] + \
        [{"paused": [{"handle": HANDLE}], "updated_at": ISO(e.T[0] + 30)}]
    g = e.gate(); e.open(); a1 = claim(g, 1); e.T[0] += 40; a2 = claim(g, 2)
    case("G3 export 1 h in the future, then exports listing us paused -> closed", len(e.sent) == 0, e, f"{a1} | {a2}")
    e = Env("g3b"); st = fresh(e); g = e.gate(); e.T[0] += 60; e.open(); a1 = claim(g, 1); n1 = len(e.sent)
    base = e.mirror
    seq = [{"paused": [], "updated_at": ISO(e.T[0] + 3600)}]

    def m():
        if seq:
            e.mreads[0] += 1; return seq.pop(0)
        d = base(); d["paused"] = [{"handle": HANDLE}]; return d
    e.mirror = m; g.mirror = m
    g.state(force=True); e.T[0] += 20; a2 = claim(g, 2); e.T[0] += 40; a3 = claim(g, 3)
    case("G3 open gate sees a future export, then paused copies -> no request", n1 == 1 and len(e.sent) == 1, e,
         f"{a1} | {a2} | {a3}")


# ---- G4: a stale kept release must not cause a false STOP
def g4():
    e = Env("g4a"); fresh(e); g = e.gate(); e.T[0] += 20
    a1 = g.request("release", "L-meta-5", "LEASE-old1", "pc")                 # closed: kept
    e.T[0] += 3 * 3600; e.open()
    e.answers = [("404", json.dumps({"error": "unknown lease"}))]
    g.retry_releases(); st = g.state(force=True)
    case("G4 kept release 3 h old -> not sent or no STOP", st == "open" and not g.closed_at, e,
         f"{a1}, release requests {sum(1 for t, p in e.sent if p.startswith('release'))}, state {st}")
    e = Env("g4b"); fresh(e); g = e.gate(); e.T[0] += 20; e.open()
    e.answers = [("404", json.dumps({"error": "unknown lease"}))]
    a = g.request("release", "L-meta-6", "LEASE-gone2", "pc"); st = g.state(force=True)
    case("G4 release answered 404 unknown lease -> released, no STOP", a.endswith(" released") and st == "open", e, f"{a}, state {st}")


# ---- G5: stop pushed during the budget wait; the re-check-to-send window measured
def g5():
    e = Env("g5"); fresh(e); g = e.gate(); e.T[0] += 20; e.open(); a1 = claim(g, 1); n1 = len(e.sent)
    real_sleep = e.sleep; fired = [0]

    def sl(s):
        if not fired[0]:
            fired[0] = 1; e.ref(f"deskgate/stop/{int(e.T[0]) + 10 ** 6}")
        real_sleep(s)
    g.sleep = sl
    a2 = claim(g, 2)
    wins = []
    for l in open(os.path.join(dg.HOME, "deskgate.log")).read().splitlines():
        d = json.loads(l)
        if d.get("http") == "intent" and "win_ms" in d:
            wins.append(d["win_ms"])
    case("G5 stop during the budget wait -> nothing sent; re-check-to-send window measured",
         n1 == 1 and len(e.sent) == 1 and len(wins) == 1, e, f"{a2}, window {('%.2f ms' % max(wins)) if wins else 'not measured'}")


# ---- G6: crash between send and log -> restart never sends the claim again
def g6():
    e = Env("g6"); fresh(e); g = e.gate(); e.T[0] += 20; e.open()
    real_send = e.send

    def crash(path, post):
        real_send(path, post); raise KeyboardInterrupt("crash after the send, before the log")
    g.send = crash
    try:
        claim(g, 8)
    except KeyboardInterrupt:
        pass
    g2 = e.gate(); e.T[0] += 20; e.open(); a = claim(g2, 8)
    case("G6 crash after send, before log -> restart sends no second claim", len(e.sent) == 1, e, f"after restart {a}")


for fn, nm in ((g1, "G1"), (g2, "G2"), (g3, "G3"), (g4, "G4"), (g5, "G5"), (g6, "G6")):
    ok_or(fn, nm)
n_fail = RESULTS.count(False)
print(f"{'ALL PASS' if not n_fail else f'{n_fail} FAIL'} {len(RESULTS)} cases, {os.path.basename(PATH)} sha256 "
      + subprocess.run(["sha256sum", PATH], capture_output=True, text=True).stdout.split()[0][:16])
sys.exit(1 if n_fail else 0)
