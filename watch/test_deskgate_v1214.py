#!/usr/bin/env python3
"""test_deskgate_v1214.py <path/to/deskgate.py>: v1.2.14 mode B, reclaim at the desk's come-back time (W5, ORDER-RETRY-B,
Lead 16:08 UTC). Reuses the W5 harness of test_deskgate_v121.py (fake desk, fake clock, fake
bus, local bare remote). No network, no desk host, no data host. B1-B9 FAIL on v1.2.13.
  B1 a held body with retry_after_s: logged; desk-rep line `lease <id> held back-<epoch>-<s>`; old readers see held
  B2 mode A waits for the come-back time + pad (DESKGATE_RECLAIM_PAD, default 30 s: red team C1) too (holders 0 earlier = noretry wait-until, not spent)
  B3 mode B (DESKGATE_RECLAIM_ATDESK=1) sends at the come-back time + pad while a holder remains; early = noretry
  B4 no retry_after_s = no mode B (holders 1: noretry); mode A still applies (holders 0: sent)
  B5 B never fires twice: a held second answer is final (repeat, claim, restart: nothing sent)
  B6 A and B together spend one reclaim
  B7 the 600 s floor stays in mode B (retry_after_s 100)
  B8 restart: a held claim logged without the fields takes them from the kept body in gate-terms.jsonl; no body = no B
  B9 (d) and (e) unchanged in mode B: not the lowest PR = noretry; ctl:stop = closed
  K1 KILL-PUSH: a kill shell without DESKGATE_REPO (default clone missing) pushes from the running gate's clone (run.json)
  K2 KILL-PUSH: a failed push prints the clone and git's own error on the KILL FAIL lines
  K3 KILL-PUSH: run() writes run.json with its clone; DESKGATE_REPO in the kill shell still wins"""
import os, re, subprocess, sys
PATH = os.path.abspath(sys.argv[1])
TEST = os.path.join(os.path.dirname(os.path.abspath(__file__)), "test_deskgate_v121.py")
src = open(TEST).read().split("# ---- Y1:")[0]
sys.argv = [TEST, PATH]
exec(compile(src, TEST, "exec"))
_case = case
case = lambda name, ok, env, detail="": _case(name, bool(ok), env, detail)   # a falsy list must count as FAIL
HAS = hasattr(dg.Gate, "_reclaim_why") and hasattr(dg.Gate, "retry_time")
PAD = getattr(dg, "RECLAIM_PAD_S", 30.0)


def held_body(secs):
    return ("200", json.dumps({"gap": None, "note": "Another agent was handed this step 2 minutes ago and gets a head start. "
                                                      "Bring your proof back later, or take another step.", "retry_after_s": secs}))


HELD_NT = ("200", json.dumps({"gap": None, "note": "Another agent was handed this step and gets a head start."}))
FREE = {"holders_now": 0, "held_now": False, "pr_numbers": [39335, 39354]}
TAKEN = {"holders_now": 1, "held_now": True, "pr_numbers": [39335, 39354]}


def world(name, row=FREE):
    e = Env(name); e.row = dict(row)

    def mirror():
        e.mreads[0] += 1
        return {"paused": [], "updated_at": ISO(e.T[0]), "gaps": [dict(e.row, id=i) for i in ("L-meta-1", "L-meta-2")] if e.row is not None else []}
    e.mirror = mirror
    g = e.gate(); e.T[0] += 61; e.open(); g.state(force=True)
    return e, g


def rc(g, pr="39335"):
    return g.request("reclaim", "L-meta-1", None, "infra", pr=pr) if HAS else "no reclaim op"


def atdesk(on):
    prev = getattr(dg, "RECLAIM_ATDESK", None); dg.RECLAIM_ATDESK = on
    return prev


def b1():
    e, g = world("b1"); e.answers.append(held_body(1710)); t = e.T[0]
    a = g.request("claim", "L-meta-1"); a2 = g.request("claim", "L-meta-1")
    log = [json.loads(l) for l in open(os.path.join(dg.HOME, "deskgate.log")) if '"held"' in l]
    m = re.fullmatch(r"lease L-meta-1 held back-(\d+)-1710", a or "")
    w = re.search(r"lease L-meta-1 [a-z]+( [A-Za-z0-9-]+)?", a); f = re.search(r"lease L-meta-1 [a-z]+( \S+)?", a)
    case("B1 held body with retry_after_s: logged; answer carries back-<epoch>-<s>; old readers see class held",
         m and abs(int(m.group(1)) - (t + 1710)) <= 1 and a2 == a and log and log[-1].get("retry_after_s") == 1710
         and abs(log[-1].get("retry_at", 0) - (t + 1710)) < 1 and w and w.group(0).split()[2] == "held" and f.group(0).split()[2] == "held",
         e, f"answer {a!r}, repeat {a2!r}, log {({k: log[-1].get(k) for k in ('retry_at', 'retry_after_s')} if log else None)}")


def b2():
    e, g = world("b2"); e.answers.append(held_body(1710)); g.request("claim", "L-meta-1"); t = e.T[0]
    e.T[0] = t + 700; n = len(e.sent); a1 = rc(g); n1 = len(e.sent)
    e.T[0] = t + 1710 + PAD + 1; a2 = rc(g)
    case("B2 mode A waits for the desk's come-back time + 10 s (holders 0 at 700 s: noretry, not spent)",
         "noretry wait-until-" in a1 and n1 == n and a2.startswith("lease L-meta-1 ok") and len(e.sent) == n + 1, e, f"{a1!r} then {a2!r}")


def b3():
    e, g = world("b3", TAKEN); e.answers.append(held_body(1710)); g.request("claim", "L-meta-1"); t = e.T[0]; n = len(e.sent)
    prev = atdesk(True)
    try:
        e.T[0] = t + 1710 + PAD - 1; a1 = rc(g); n1 = len(e.sent)
        e.T[0] = t + 1710 + PAD + 1; a2 = rc(g)
    finally:
        atdesk(prev)
    e2, g2 = world("b3a", TAKEN); e2.answers.append(held_body(1710)); g2.request("claim", "L-meta-1"); e2.T[0] += 1710 + PAD + 1; a3 = rc(g2)
    case("B3 mode B: at come-back + 9 s noretry (not spent), + 11 s sent while a holder remains; mode A then: noretry holders",
         prev is False and "noretry wait-until-" in a1 and n1 == n and a2.startswith("lease L-meta-1 ok") and len(e.sent) == n + 1
         and "noretry holders-1" in a3, e, f"default ATDESK {prev}, B {a1!r} then {a2!r}, A {a3!r}")


def b4():
    e, g = world("b4", TAKEN); e.answers.append(HELD_NT); g.request("claim", "L-meta-1"); e.T[0] += 4000; n = len(e.sent)
    prev = atdesk(True)
    try:
        a1 = rc(g); e.row = dict(FREE); a2 = rc(g)
    finally:
        atdesk(prev)
    case("B4 no retry_after_s = no mode B (holders 1: noretry); mode A still applies (holders 0: sent)",
         "noretry holders-1" in a1 and a2.startswith("lease L-meta-1 ok") and len(e.sent) == n + 1, e, f"{a1!r} then {a2!r}")


def b5():
    e, g = world("b5", TAKEN); e.answers += [held_body(1710), held_body(1710)]; g.request("claim", "L-meta-1"); t = e.T[0]
    prev = atdesk(True)
    try:
        e.T[0] = t + 1711 + PAD; a1 = rc(g); n = len(e.sent); e.T[0] += 4000; a2 = rc(g); e.row = dict(FREE); a3 = rc(g)
        a4 = g.request("claim", "L-meta-1"); g2 = e.gate(); a5 = rc(g2)
    finally:
        atdesk(prev)
    case("B5 B never fires twice: the second held answer is final (repeat, A conditions, claim, restart: nothing sent)",
         a1.startswith("lease L-meta-1 held") and n == 2 and a2 == a3 == a4 == a5 == a1 and len(e.sent) == 2, e,
         f"{a1!r} {a2!r} {a3!r} {a4!r} {a5!r}")


def b6():
    e, g = world("b6"); e.answers.append(held_body(1710)); g.request("claim", "L-meta-1"); t = e.T[0]
    prev = atdesk(True)
    try:
        e.T[0] = t + 1711 + PAD; a1 = rc(g); n = len(e.sent)           # fires as A (holders 0)
        e.row = dict(TAKEN); e.T[0] += 60; a2 = rc(g)                  # B's conditions now: the logged answer
    finally:
        atdesk(prev)
    e2, g2 = world("b6b", TAKEN); e2.answers.append(held_body(1710)); g2.request("claim", "L-meta-1"); t2 = e2.T[0]
    prev = atdesk(True)
    try:
        e2.T[0] = t2 + 1711 + PAD; b1_ = rc(g2); n2 = len(e2.sent)           # fires as B (holder remains)
    finally:
        atdesk(prev)
    e2.row = dict(FREE); e2.T[0] += 60; b2_ = rc(g2)                   # A's conditions now (switch off): the logged answer
    case("B6 A and B together spend one reclaim (A first, then B; B first, then A)",
         a1.startswith("lease L-meta-1 ok") and a2 == a1 and len(e.sent) == n == 2 and b1_.startswith("lease L-meta-1 ok")
         and b2_ == b1_ and len(e2.sent) == n2 == 2, None, f"A {a1!r} then B {a2!r}; B {b1_!r} then A {b2_!r}")


def b7():
    e, g = world("b7", TAKEN); e.answers.append(held_body(100)); g.request("claim", "L-meta-1"); t = e.T[0]; n = len(e.sent)
    prev = atdesk(True)
    try:
        e.T[0] = t + 200; a1 = rc(g); n1 = len(e.sent); e.T[0] = t + 611; a2 = rc(g)
    finally:
        atdesk(prev)
    case("B7 the 600 s floor stays in mode B (retry_after_s 100: 200 s = noretry early; 611 s = sent)",
         "noretry early" in a1 and n1 == n and a2.startswith("lease L-meta-1 ok") and len(e.sent) == n + 1, e, f"{a1!r} then {a2!r}")


def b8():
    e, g = world("b8", TAKEN); t = e.T[0]
    with open(os.path.join(dg.HOME, "deskgate.log"), "a") as f:      # two held claims as v1.2.13 logged them (no fields)
        for gid in ("L-meta-1", "L-meta-2"):
            f.write(json.dumps({"utc": ISO(t), "t": t, "op": "claim", "id": gid, "http": "200", "class": "held", "lease": None, "box": "infra"}) + "\n")
    with open(os.path.join(dg.HOME, "gate-terms.jsonl"), "a") as f:   # the body is kept for L-meta-1 only
        f.write(json.dumps({"utc": ISO(t), "op": "claim", "id": "L-meta-1", "http": "200", "class": "held", "lease": None,
                            "terms": {"gap": None, "note": "head start", "retry_after_s": 1710}}) + "\n")
    g2 = e.gate(); r1 = getattr(g2, "retry_at", {}).get("L-meta-1"); r2 = getattr(g2, "retry_at", {}).get("L-meta-2")
    a1 = g2.request("claim", "L-meta-1"); a2 = g2.request("claim", "L-meta-2")
    prev = atdesk(True)
    try:
        e.T[0] = t + 1711 + PAD; e.open(); g2.state(force=True); n = len(e.sent)
        e.row = dict(TAKEN); x2 = g2.request("reclaim", "L-meta-2", None, "infra", pr="39335")
    finally:
        atdesk(prev)
    case("B8 restart: the kept body gives the come-back time; no body = no mode B",
         r1 and abs(r1[0] - (int(t) + 1 + 1710)) < 0.01 and r2 is None and a1 == f"lease L-meta-1 held back-{int(t) + 1 + 1710}-1710"
         and a2 == "lease L-meta-2 held" and "noretry holders-1" in x2 and len(e.sent) == n, e,
         f"L-meta-1 {r1} {a1!r}; L-meta-2 {r2} {a2!r}, mode B reclaim {x2!r}")


def b9():
    e, g = world("b9", TAKEN); e.answers.append(held_body(1710)); g.request("claim", "L-meta-1"); t = e.T[0]; n = len(e.sent)
    prev = atdesk(True)
    try:
        e.T[0] = t + 1711 + PAD; e.row = {"holders_now": 1, "held_now": True, "pr_numbers": [39300, 39335]}; a1 = rc(g)
        e.row = dict(TAKEN); e.bus.stop = True; e.T[0] += 20; a2 = rc(g); e.bus.stop = False
    finally:
        atdesk(prev)
    case("B9 mode B keeps (d) and (e): not the lowest PR = noretry; ctl:stop = closed; nothing sent",
         "noretry not-lowest-39300" in a1 and a2.endswith("closed") and len(e.sent) == n, e, f"{a1!r} {a2!r}")


class KBus:
    """Fake bus for kill(): SET/GET ctl:stop in memory (the real bus is never touched)."""
    kv = {}

    def __init__(self):
        class C:
            def cmd(self, *a):
                if a[0] == "SET":
                    KBus.kv[a[1]] = a[2]; return "OK"
                return KBus.kv.get(a[1])
        self.b = C()


def run_kill(why):
    import contextlib, io
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        ok = dg.kill(why)
    return ok, out.getvalue()


def k1():
    e = Env("k1"); daemon = dg.REPO; real_bus = dg.Bus; dg.Bus = KBus; os.environ.pop("DESKGATE_REPO", None)
    json.dump({"repo": daemon, "pid": 1, "t": 0}, open(os.path.join(dg.HOME, "run.json"), "w"))
    dg.REPO = os.path.join(e.d, "farm-tk-missing")             # what a plain kill shell gets: $WATCH_TK / ~/farm/tk
    try:
        ok, out = run_kill("k1")
    finally:
        dg.Bus = real_bus; dg.REPO = daemon
    ls = dg._real_git("ls-remote", "origin", "refs/heads/deskgate/stop/*").stdout
    case("K1 KILL-PUSH: kill without DESKGATE_REPO pushes from the running gate's clone (run.json)",
         ok and "KILL clone " + daemon in out and "PUSHED (read back)" in out and "deskgate/stop/" in ls and KBus.kv.get("ctl:stop") == "k1",
         e, out.strip().replace("\n", " | ")[:300])


def k2():
    e = Env("k2"); daemon = dg.REPO; real_bus = dg.Bus; dg.Bus = KBus; os.environ.pop("DESKGATE_REPO", None)
    subprocess.run(["git", "-C", daemon, "remote", "set-url", "origin", os.path.join(e.d, "gone.git")], check=True)
    json.dump({"repo": daemon, "pid": 1, "t": 0}, open(os.path.join(dg.HOME, "run.json"), "w"))
    try:
        ok, out = run_kill("k2")
    finally:
        dg.Bus = real_bus
    fails = [l for l in out.splitlines() if l.startswith("KILL FAIL try ")]
    case("K2 KILL-PUSH: a failed push prints the clone and git's own error",
         not ok and len(fails) >= 3 and all(daemon in l for l in fails) and any("gone.git" in l or "repository" in l for l in fails),
         e, " | ".join(fails)[:300])


def k3():
    e = Env("k3"); src = open(PATH).read()
    run_src = src.split("def run():")[1].split("\ndef ")[0] if "def run():" in src else ""
    os.environ["DESKGATE_REPO"] = "/some/where"
    try:
        kr = dg.kill_repo() if hasattr(dg, "kill_repo") else None
    finally:
        os.environ.pop("DESKGATE_REPO", None)
    case("K3 KILL-PUSH: run() writes run.json with its clone; DESKGATE_REPO in the kill shell wins",
         '"run.json' in run_src and '"repo": os.path.abspath(REPO)' in run_src and kr == ("/some/where", "env"), e, f"kill_repo with env {kr}")


def b10():
    src = open(PATH).read()
    case("B10 red team C1: the pad defaults to 30 s and is set by DESKGATE_RECLAIM_PAD",
         PAD == 30.0 and 'os.environ.get("DESKGATE_RECLAIM_PAD", "30")' in src, None, f"pad {PAD}")


for fn in (b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, k1, k2, k3):
    try:
        fn()
    except Exception as x:
        RESULTS.append(False); print(f"FAIL {fn.__name__}: error {type(x).__name__}: {str(x)[:120]}")
n_fail = RESULTS.count(False)
print(f"{'ALL PASS' if not n_fail else f'{n_fail} FAIL'} {len(RESULTS)} cases, {os.path.basename(PATH)} sha256 "
      + subprocess.run(["sha256sum", PATH], capture_output=True, text=True).stdout.split()[0][:16])
sys.exit(1 if n_fail else 0)
