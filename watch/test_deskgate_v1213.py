#!/usr/bin/env python3
"""test_deskgate_v1213.py <path/to/deskgate.py>: v1.2.13 reclaim (W5, Lead 15:47 UTC: rival leases lapse
while upstream merging stalls). Reuses the W5 harness of test_deskgate_v121.py (fake desk, fake clock, fake bus, local
bare remote). No network, no desk host, no data host. Every case FAILS on v1.2.12 (no reclaim op).
  R1 held 600 s ago, holders 0, our PR lowest: ONE request, ok; a repeat and a claim get it from the log (restart too)
  R2 (a) first answer not held (ok, gone) or no claim at all: noretry, nothing sent
  R3 (b) 599 s: noretry early, NOT spent: at 601 s it is sent
  R4 (c) holders_now 1 / held_now true / id not in the export: noretry, nothing sent
  R5 (d) our PR not the lowest, not listed, or odd: noretry, nothing sent
  R6 a second held is final: repeat reclaim, claim and a restart all answer held, nothing sent
  R7 (e) ctl:stop set, our handle paused, DESKGATE_RECLAIM=0: nothing sent; budget gap kept after a claim
  R8 (c) an export dated before the held claim never allows it
  R9 a reclaim intent with no logged answer (crash) = spent after a restart: closed, nothing sent
  R10 bus parse/route: `reclaim <id> <pr> <box> <epoch>` reaches the gate with pr; the ref path (no pr) = noretry"""
import os, subprocess, sys
PATH = os.path.abspath(sys.argv[1])
TEST = os.path.join(os.path.dirname(os.path.abspath(__file__)), "test_deskgate_v121.py")
src = open(TEST).read().split("# ---- Y1:")[0]
sys.argv = [TEST, PATH]
exec(compile(src, TEST, "exec"))
_case = case
case = lambda name, ok, env, detail="": _case(name, bool(ok), env, detail)   # a falsy list must count as FAIL
HELD = ("409", json.dumps({"error": "this step is held by another agent"}))
GONE_A = ("410", json.dumps({"error": "proved first"}))
HAS = hasattr(dg.Gate, "_reclaim_why")


def world(name, rows=None):
    """Open gate; the export serves ROW (mutable) for every id; held answer first."""
    e = Env(name)
    e.row = {"holders_now": 0, "held_now": False, "pr_numbers": [39335, 39354]}
    e.pause = []

    def mirror():
        e.mreads[0] += 1
        gaps = [dict(e.row, id=i) for i in (rows or ["L-meta-1"])] if e.row is not None else []
        return {"paused": list(e.pause), "updated_at": ISO(e.T[0]), "gaps": gaps}
    e.mirror = mirror
    g = e.gate(); e.T[0] += 61; e.open(); g.state(force=True)
    return e, g


def rc(g, gid="L-meta-1", pr="39335"):
    return g.request("reclaim", gid, None, "infra", pr=pr) if HAS else "no reclaim op"


def first_held(e, g, gid="L-meta-1", ans=HELD):
    e.answers.append(ans)
    return g.request("claim", gid)


def r1():
    e, g = world("r1"); a0 = first_held(e, g); e.T[0] += 600
    a1 = rc(g); n1 = len(e.sent)
    a2, a3 = rc(g), g.request("claim", "L-meta-1")
    g2 = e.gate(); a4, a5 = rc(g2), g2.request("claim", "L-meta-1")
    case("R1 held 600 s ago, holders 0, our PR lowest: one request, ok; repeats and a restart answer from the log",
         a0 == "lease L-meta-1 held" and a1.startswith("lease L-meta-1 ok ") and n1 == 2 and a2 == a3 == a4 == a5 == a1
         and len(e.sent) == 2 and "gap=L-meta-1" in e.sent[-1][1], e,
         f"first {a0!r}, reclaim {a1!r}, sent {n1}, repeat {a2!r}, claim {a3!r}, after restart {a4!r} / {a5!r}")


def r2():
    e, g = world("r2", rows=["L-meta-1", "L-meta-2", "L-meta-3"])
    g.request("claim", "L-meta-1"); first_held(e, g, "L-meta-2", GONE_A); e.T[0] += 700; n = len(e.sent)
    a1, a2, a3 = rc(g, "L-meta-1"), rc(g, "L-meta-2"), rc(g, "L-meta-3")
    case("R2 (a) first answer ok / gone / none: noretry first-not-held, nothing sent",
         all(x.endswith("noretry first-not-held") for x in (a1, a2, a3)) and len(e.sent) == n, e, f"{a1!r} {a2!r} {a3!r}")


def r3():
    e, g = world("r3"); first_held(e, g); e.T[0] += 599; n = len(e.sent)
    a1 = rc(g); n1 = len(e.sent); e.T[0] += 2; a2 = rc(g)
    case("R3 (b) 599 s: noretry early, not spent; 601 s: sent once",
         "noretry early" in a1 and n1 == n and a2.startswith("lease L-meta-1 ok") and len(e.sent) == n + 1, e, f"{a1!r} then {a2!r}")


def r4():
    out = []
    for k, row in enumerate(({"holders_now": 1, "held_now": True, "pr_numbers": [39335]},
                             {"holders_now": 0, "held_now": True, "pr_numbers": [39335]},
                             {"held_now": False, "pr_numbers": [39335]}, None)):
        e, g = world(f"r4{k}"); first_held(e, g); e.T[0] += 700; e.row = row; n = len(e.sent)
        out.append((rc(g), len(e.sent) == n))
    case("R4 (c) holders 1 / held_now true / no holders field / id not listed: noretry, nothing sent",
         all("noretry" in a and same for a, same in out) and "not-listed" in out[3][0], None, f"{[a for a, _ in out]}")


def r5():
    e, g = world("r5"); first_held(e, g); e.T[0] += 700; n = len(e.sent)
    e.row = {"holders_now": 0, "held_now": False, "pr_numbers": [39300, 39335]}; a1 = rc(g)
    e.row = {"holders_now": 0, "held_now": False, "pr_numbers": [39354]}; a2 = rc(g)
    e.row = {"holders_now": 0, "held_now": False, "pr_numbers": [39335]}; a3 = rc(g, pr="x1"); a4 = rc(g, pr=None)
    case("R5 (d) not lowest / not listed / odd pr / no pr: noretry, nothing sent",
         "not-lowest-39300" in a1 and "pr-not-listed" in a2 and "pr-odd" in a3 and "pr-odd" in a4 and len(e.sent) == n, e,
         f"{a1!r} {a2!r} {a3!r} {a4!r}")


def r6():
    e, g = world("r6"); first_held(e, g); e.T[0] += 700; e.answers.append(HELD)
    a1 = rc(g); n = len(e.sent); e.T[0] += 700
    a2, a3 = rc(g), g.request("claim", "L-meta-1"); g2 = e.gate(); a4 = rc(g2)
    case("R6 a second held is final: repeat, claim and restart answer held, nothing sent",
         a1 == a2 == a3 == a4 == "lease L-meta-1 held" and n == 2 and len(e.sent) == 2, e, f"{a1!r} {a2!r} {a3!r} {a4!r}")


def r7():
    e, g = world("r7"); first_held(e, g); e.T[0] += 700; n = len(e.sent)
    e.bus.stop = True; e.T[0] += 20; a1 = rc(g); e.bus.stop = False
    e2, g2 = world("r7b"); first_held(e2, g2); e2.T[0] += 700; n2 = len(e2.sent)
    e2.pause = [{"handle": dg.HANDLE}]; e2.T[0] += 31; a2 = rc(g2)
    e3, g3 = world("r7c"); first_held(e3, g3); e3.T[0] += 700; n3 = len(e3.sent)
    on = getattr(dg, "RECLAIM_ON", True); dg.RECLAIM_ON = False; a3 = rc(g3); dg.RECLAIM_ON = on
    e4, g4 = world("r7d", rows=["L-meta-1", "L-meta-2"]); first_held(e4, g4); e4.T[0] += 700
    g4.request("claim", "L-meta-2"); t_c = e4.sent[-1][0]; a4 = rc(g4); t_r = e4.sent[-1][0] if len(e4.sent) == 3 else None
    case("R7 (e) ctl:stop / paused / switch off: nothing sent; after a claim the reclaim keeps the gap",
         a1.endswith("closed") and len(e.sent) == n and a2.endswith("closed") and len(e2.sent) == n2 and a3.endswith("noretry off")
         and len(e3.sent) == n3 and a4.startswith("lease L-meta-1 ok") and t_r is not None and t_r - t_c >= dg.GAP_S, None,
         f"stop {a1!r}, paused {a2!r}, off {a3!r}, after a claim {a4!r} gap {None if t_r is None else round(t_r - t_c, 1)} s")


def r8():
    e, g = world("r8"); first_held(e, g); t1 = e.T[0]; e.T[0] += 700
    if not HAS:
        case("R8 export dated before the held claim", False, e, "no reclaim op"); return
    g.mirror = lambda: {"paused": [], "updated_at": ISO(t1 - 5), "gaps": [dict(e.row, id="L-meta-1")]}
    g._mr = (0.0, None)
    w = g._reclaim_why("L-meta-1", "39335", fresh=True)
    case("R8 (c) an export dated before the held claim never allows a reclaim", w == "export-before-claim", e, f"why {w!r}")


def r9():
    e, g = world("r9"); first_held(e, g); e.T[0] += 700
    g._log("reclaim", "L-meta-1", "intent", "intent", None, "infra", sync=True)   # crash: sent, answer never logged
    g2 = e.gate(); n = len(e.sent); a = rc(g2)
    case("R9 a reclaim intent without an answer is spent after a restart: closed, nothing sent",
         a == "lease L-meta-1 closed" and len(e.sent) == n, e, f"{a!r}")


def r10():
    q = dg.parse("reclaim L-meta-1 39335 infra 1795780000")
    e, g = world("r10"); first_held(e, g); e.T[0] += 700; seen = []
    real = g.request
    viaref = real(*q[:4]) if q else None                       # what refs_loop does: pr lands in the lease slot
    g.request = lambda *a, **k: seen.append((a, k)) or real(*a, **k)
    ans = dg.answer_bus(g, e.bus, "reclaim L-meta-1 39335 infra", t_rx=e.T[0]) if q else None
    case("R10 bus: parse + route with pr; the ref path (no pr) answers noretry",
         q is not None and q[:4] == ("reclaim", "L-meta-1", "39335", "infra") and seen and seen[0][1].get("pr") == "39335"
         and ans and ans.startswith("lease L-meta-1 ok") and viaref and "noretry" in viaref, e,
         f"parse {q}, bus answer {ans!r}, ref path {viaref!r}")


for fn in (r1, r2, r3, r4, r5, r6, r7, r8, r9, r10):
    try:
        fn()
    except Exception as x:
        RESULTS.append(False); print(f"FAIL {fn.__name__}: error {type(x).__name__}: {str(x)[:120]}")
n_fail = RESULTS.count(False)
print(f"{'ALL PASS' if not n_fail else f'{n_fail} FAIL'} {len(RESULTS)} cases, {os.path.basename(PATH)} sha256 "
      + subprocess.run(["sha256sum", PATH], capture_output=True, text=True).stdout.split()[0][:16])
sys.exit(1 if n_fail else 0)
