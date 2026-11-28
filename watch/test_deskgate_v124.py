#!/usr/bin/env python3
"""test_deskgate_v124.py <path/to/deskgate.py>: red team REVIEW-0730 N1-N6, the rules-op switch, and the five never-list
lines it found untested (a-e). Reuses the W5 harness of test_deskgate_v121.py (fake desk, fake clock, fake bus, local bare
remote). No network, no desk host, no data host. Cases marked [regression] pass on v1.2.3 too; all others must fail there."""
import json, os, subprocess, sys, threading, time
PATH = os.path.abspath(sys.argv[1])
TEST = os.path.join(os.path.dirname(os.path.abspath(__file__)), "test_deskgate_v121.py")
src = open(TEST).read().split("# ---- Y1:")[0]
sys.argv = [TEST, PATH]
exec(compile(src, TEST, "exec"))
JOIN = "JOIN THE DESK\n" + "One request every few seconds at most.\n" * 10


def run(fn, name):
    try:
        fn()
    except Exception as x:
        RESULTS.append(False); print(f"FAIL {name}: error {type(x).__name__}: {str(x)[:90]} [-]")


def fresh(e, q=None):
    st = {"frozen": None, "q": q if q is not None else []}

    def m():
        e.mreads[0] += 1
        if st["q"]:
            return st["q"].pop(0)
        u = st["frozen"] if st["frozen"] is not None else e.T[0] - 50
        return {"paused": [], "updated_at": ISO(u)}
    e.mirror = m
    return st


def rules_gate(e, on=True):
    if hasattr(dg, "RULES_ON"):
        dg.RULES_ON = on
    e.fetched = []
    e.fans = []

    def fetch(url, etag, lastmod):
        e.fetched.append((e.T[0], url))
        return e.fans.pop(0) if e.fans else ("200", JOIN, '"E1"', None)
    try:
        g = dg.Gate(send=e.send, mirror=e.mirror, bus=e.bus, clock=e.clock, sleep=e.sleep, fetch=fetch)
    except TypeError:
        g = dg.Gate(send=e.send, mirror=e.mirror, bus=e.bus, clock=e.clock, sleep=e.sleep)
    return g


def opened(e, g):
    e.T[0] += 61; e.ref(f"deskgate/open/{int(e.T[0])}"); e.T[0] += 1


# N1: wall clock steps back 10 min, exports freeze -> closed 120 s after the last new export (elapsed time)
def n1():
    e = Env("n1"); wall, mono = [e.T[0]], [5000.0]
    st = {"frozen": None}

    def m():
        e.mreads[0] += 1
        return {"paused": [], "updated_at": ISO(st["frozen"] if st["frozen"] is not None else wall[0] - 50)}

    def sl(s):
        wall[0] += max(0, s); mono[0] += max(0, s)
    kw = dict(send=e.send, mirror=m, bus=e.bus, clock=lambda: wall[0], sleep=sl)
    try:
        g = dg.Gate(mono=lambda: mono[0], **kw)
    except TypeError:
        g = dg.Gate(**kw)
    sl(60); e.ref(f"deskgate/open/{int(wall[0])}"); sl(20); a1 = claim(g, 1); n = len(e.sent)
    st["frozen"] = wall[0] - 50; wall[0] -= 600; sl(130); a2 = g.state(force=True)
    case("N1 wall clock steps back 600 s, export frozen 130 s (elapsed) -> closed", n == 1 and a2 != "open", e, f"{a1} | state {a2}")


# N2: data-host copy A lists us paused; mount copy B, read in the same pass, is dated 1 h ahead and not paused -> closed;
# not wedged: once B is gone and real exports flow, a new open ref opens the gate again
def n2():
    e = Env("n2"); st = fresh(e); f = os.path.join(e.d, "mount-gaps.json")
    json.dump({"paused": [], "updated_at": ISO(e.T[0] - 50)}, open(f, "w"))
    old = dg.MIRROR_FILE; dg.MIRROR_FILE = f
    try:
        g = e.gate(); e.T[0] += 20; e.open(); a1 = claim(g, 1)
        st["q"] = [{"paused": [{"handle": HANDLE}], "updated_at": ISO(e.T[0] - 40)}]
        json.dump({"paused": [], "updated_at": ISO(e.T[0] + 3600)}, open(f, "w")); g._mf = (-1e18, None)
        e.T[0] += 5; a2 = claim(g, 2); n2_ = len(e.sent)
        json.dump({"paused": [], "updated_at": ISO(e.T[0] + 125 - 50)}, open(f, "w"))
        e.T[0] += 125; g._mf = (-1e18, None); g.state(force=True)   # v1.2.6 F2: gate sees the listing end first
        e.open(); g.state(force=True); a3 = claim(g, 3)
    finally:
        dg.MIRROR_FILE = old
    case("N2 paused copy + future unpaused copy in one pass -> closed; reopens 2 min later with a new open ref",
         (n2_, len(e.sent)) == (1, 2), e, f"{a1} | {a2} | {a3}")


# N3 / never-list (e): the rules fetch never delays a claim, and yields while claims wait
def n3():
    e = Env("n3"); fresh(e); g = rules_gate(e); opened(e, g)
    done = {}

    def slow_fetch(url, etag, lastmod):
        e.fetched.append((e.T[0], url))
        th = threading.Thread(target=lambda: done.update(a=claim(g, 31))); th.start(); th.join(3.0)
        done["during"] = "a" in done
        return "200", JOIN, '"E1"', None
    g.fetch = slow_fetch
    t0 = time.monotonic(); r = g.rules_tick(); dt = time.monotonic() - t0
    case("N3/(e) a claim during the rules GET is answered at once (lock not held)", done.get("during") is True, e,
         f"rules {r}, claim {'answered during the GET' if done.get('during') else 'blocked'} {done.get('a', '-')}, tick {dt:.1f} s")
    e = Env("n3b"); fresh(e); g = rules_gate(e); opened(e, g); g.claims_waiting = 6
    r = g.rules_tick(); g.claims_waiting = 0
    case("N3 rules fetch due while 6 claims wait -> no fetch (claims first)", len(e.fetched) == 0, e, f"rules {r}")


# N4: one request ref cannot be deleted (gone, ruleset, race) -> the other answers land this round; a request re-pushed
# by its caller (new sha) between the answer and the flush is not deleted (never lose a request)
def n4():
    e = Env("n4"); g = e.gate(bus=None)
    hook = f"{e.d}/r.git/hooks/update"
    open(hook, "w").write('#!/bin/sh\n[ "$1" = refs/heads/gatereq/L-meta-62 ] && [ "$3" = 0000000000000000000000000000000000000000 ] && exit 1\nexit 0\n')
    os.chmod(hook, 0o755)
    for i in (61, 62):
        dg._real_git("push", "-q", "origin", f"{dg._marker(f'claim L-meta-{i} cloud')}:refs/heads/gatereq/L-meta-{i}")
    dg.refs_loop(g, once=True)
    lr = dg._real_git("ls-remote", "origin", "refs/heads/lease/*", "refs/heads/gatereq/*").stdout
    case("N4 one request ref cannot be deleted -> the other answer lands this round", "lease/L-meta-61" in lr
         and "gatereq/L-meta-61" not in lr, e, f"lease/L-meta-61 {'yes' if 'lease/L-meta-61' in lr else 'no'}")
    e = Env("n4b"); g = e.gate(bus=None)
    dg._real_git("push", "-q", "origin", f"{dg._marker('claim L-meta-63 cloud')}:refs/heads/gatereq/L-meta-63")
    real_req = g.request

    def req(op, gid, *a, **k):
        ans = real_req(op, gid, *a, **k)                 # the caller gives up and asks again (new sha) meanwhile
        dg._real_git("push", "-q", "-f", "origin", f"{dg._marker('claim L-meta-63 cloud again')}:refs/heads/gatereq/L-meta-63")
        return ans
    g.request = req
    dg.refs_loop(g, once=True)
    lr = dg._real_git("ls-remote", "origin", "refs/heads/gatereq/*").stdout
    case("N4 a request re-pushed before the flush is not deleted (kept for the next round)", "gatereq/L-meta-63" in lr, e,
         f"new request ref {'kept' if 'gatereq/L-meta-63' in lr else 'DELETED'}")


# N5: join.txt 404/301 -> RULES-GONE, rules op stops, gate keeps serving claims
def n5():
    for code in ("404", "301"):
        e = Env("n5" + code); fresh(e); g = rules_gate(e); opened(e, g); e.fans = [(code, "", None, None)]
        r = g.rules_tick(); a = claim(g, 40)
        e.T[0] += 1900; r2 = g.rules_tick()
        gone = any("RULES-GONE" in m for c, m in e.bus.pubs)
        case(f"N5 join.txt {code} -> RULES-GONE, rules op stops, claims still served", " ok " in a and gone and len(e.fetched) == 1,
             e, f"rules {r}, claim {a}, alert {'yes' if gone else 'no'}, next due tick {r2}")


# N6: the ref read fails at a local close; a later open ref must reopen the gate
def n6():
    e = Env("n6"); fresh(e); g = e.gate(); e.T[0] += 20; e.open()
    cg = dg._git; fail = [False]

    def flaky(*a, **k):
        if fail[0] and a and a[0] == "ls-remote":
            return subprocess.CompletedProcess(a, 128, "", "fatal: unable to access")
        return cg(*a, **k)
    dg._git = flaky
    real_send = e.send

    def send429(path, post):
        real_send(path, post); fail[0] = True
        return "429", json.dumps({"error": "too many requests"})
    g.send = send429
    a1 = claim(g, 1); g.send = real_send; fail[0] = False
    e.T[0] += 30; e.open(); a2 = claim(g, 2)
    dg._git = cg
    case("N6 ref read fails at the close, a new open ref later -> reopens (not swallowed)", len(e.sent) == 2, e, f"{a1} | {a2}")


def switch():
    e = Env("sw"); fresh(e); g = rules_gate(e, on=False); opened(e, g)
    r = g.rules_tick()
    case("SWITCH rules op off by default (DESKGATE_RULES_ON unset) -> 0 fetches", len(e.fetched) == 0, e, f"rules {r}")


def never_a():
    e = Env("nva"); fresh(e); g = rules_gate(e); opened(e, g); e.answers = [("429", "{}")]
    a = claim(g, 1); r = g.rules_tick()
    case("(a) [regression] after a local close (429 on a claim) -> 0 rules fetches", len(e.fetched) == 0, e, f"{a}, rules {r}")


def never_b():
    for code in ("403", "503"):
        e = Env("nvb" + code); fresh(e); g = rules_gate(e); opened(e, g); e.fans = [(code, "x", None, None)]
        r = g.rules_tick(); a = claim(g, 2)
        case(f"(b) [regression] join.txt {code} closes the gate", len(e.sent) == 0 and a.endswith(" closed"), e, f"rules {r}, claim {a}")


def never_c():
    e = Env("nvc"); g = e.gate(); cmds = []; real_run = dg.subprocess.run

    def run_(cmd, *a, **k):
        if cmd and cmd[0] == "curl":
            cmds.append(list(cmd)); return subprocess.CompletedProcess(cmd, 0, JOIN + "\n200", "")
        return real_run(cmd, *a, **k)
    ip = dg.desk_ip; dg.desk_ip = lambda: "127.0.0.1"; dg.subprocess.run = run_
    try:
        out = g._curl_rules(dg.RULES_URL, '"E1"', "Fri, 27 Nov 2026 06:00:00 GMT") if hasattr(g, "_curl_rules") else None
    finally:
        dg.subprocess.run = real_run; dg.desk_ip = ip
    c = cmds[0] if cmds else []
    hdr = [c[i + 1] for i, x in enumerate(c) if x == "-H"]
    bad = [x for x in c if x in ("-L", "--location", "-b", "--cookie", "-c", "--cookie-jar")] + \
          [x for x in c if "?" in x or "handle" in x.lower() or "model" in x.lower() or HANDLE in x]
    ok = bool(c) and "--max-redirs" in c and c[c.index("--max-redirs") + 1] == "0" and not bad \
        and all(h.split(":")[0] in ("If-None-Match", "If-Modified-Since") for h in hdr) and c[-1].endswith("/join.txt")
    case("(c) [regression] curl: no redirect, no query, no cookie, no handle/model, only conditional headers", ok, e,
         f"args {' '.join(x for x in c if x.startswith('-'))}, bad {bad}, headers {[h.split(':')[0] for h in hdr]}")


def never_d():
    e = Env("nvd"); fresh(e); g = rules_gate(e); e.T[0] += 5; e.ref(f"deskgate/open/{int(e.T[0])}"); e.T[0] += 20
    r = g.rules_tick()
    case("(d) [regression] fresh HOME, gate open 25 s after start -> no fetch in the first 60 s", len(e.fetched) == 0, e, f"rules {r}")


for fn in (n1, n2, n3, n4, n5, n6, switch, never_a, never_b, never_c, never_d):
    run(fn, fn.__name__)
n_fail = RESULTS.count(False)
print(f"{'ALL PASS' if not n_fail else f'{n_fail} FAIL'} {len(RESULTS)} cases, {os.path.basename(PATH)} sha256 "
      + subprocess.run(["sha256sum", PATH], capture_output=True, text=True).stdout.split()[0][:16])
sys.exit(1 if n_fail else 0)
