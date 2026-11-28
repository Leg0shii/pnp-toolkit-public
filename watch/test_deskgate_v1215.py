#!/usr/bin/env python3
"""test_deskgate_v1215.py <path/to/deskgate.py>: v1.2.15 op `next` (Lead 07:31 UTC 28 Nov). Reuses the W5 harness of
test_deskgate_v121.py (fake desk, fake clock, fake bus, local bare remote). No network, no desk host, no data host.
  N1 off without the switch ref: nothing sent, `ask off`
  N2 switch on, no lease held: path next?handle=Leg0shii&model=... (no gap, no another); `ask ok <id> <lease>`; gate-asks.jsonl whole answer
  N3 one lease held: &another=1; at 3 held: `ask held3`, nothing sent
  N4 spacing and budget shared with claims: claim then ask, ask then claim, each >= GAP_S apart; the ask counts in the 30 min window
  N5 two asks within 30 s: the second is `ask early`
  N6 http 429: the gate closes, `ask closed`, body and Retry-After in gate-errors.jsonl; a claim 429 logs the same
  N7 empty answer (gap null + retry_after_s): `ask empty <s>`, the gate stays open
  N8 warning text in the answer = hard stop; an unknown shape = hard stop
  N9 an ok ask spends its id: a later claim for it sends nothing and returns the ask's lease; survives a restart
  N10 parse(`next pc <epoch>`) and answer_bus route it; the ref path refuses it
  N11 the switch is read again right before the send: switch gone while the ask waits for spacing = `ask off`, nothing sent
  N12 the hand tool refuses a second use and sends nothing without the first
  N13 default off, spacing floor still 10, op list unchanged (no other new op)"""
import os, re, subprocess, sys
PATH = os.path.abspath(sys.argv[1])
TEST = os.path.join(os.path.dirname(os.path.abspath(__file__)), "test_deskgate_v121.py")
src = open(TEST).read().split("# ---- Y1:")[0]
sys.argv = [TEST, PATH]
exec(compile(src, TEST, "exec"))
_case = case
case = lambda name, ok, env, detail="": _case(name, bool(ok), env, detail)
HAS = hasattr(dg.Gate, "_ask_switch") and hasattr(dg.Gate, "classify_ask")
GAP = {"id": "L-meta-47116", "title": "Table 2: for the monotone six-input f with table 0x1234", "kind": "tl6", "statement": "S" * 900}


def ok_body(e, gid="L-meta-47116", lid="LID-ASK"):
    return "200", json.dumps({"gap": dict(GAP, id=gid), "lease": {"id": lid, "expires_at": ISO(e.T[0] + 1800)},
                              "terms": {"points": 30, "kind": "tl6", "issued_at": ISO(e.T[0])}})


def world(name, switch=True):
    e = Env(name); g = e.gate(); e.T[0] += 61; e.open(); g.state(force=True)
    if switch:
        e.ref("deskgate/ask_on")
    return e, g


def ask(g):
    return g.request("next", "next", None, "pc") if HAS else "no next op"


def recs(e, name):
    try:
        return [json.loads(l) for l in open(os.path.join(dg.HOME, name)).read().splitlines()]
    except OSError:
        return []


def n1():
    e, g = world("n1", switch=False); a = ask(g)
    case("N1 off without the switch ref", a == "ask off" and not e.sent, e, a)


def n2():
    e, g = world("n2"); e.answers.append(ok_body(e)); a = ask(g)
    r = recs(e, "gate-asks.jsonl")
    p = e.sent[0][1] if e.sent else ""
    case("N2 ok ask: path, answer line and the whole answer logged",
         a == "ask ok L-meta-47116 LID-ASK" and p == f"next?handle={dg.HANDLE}&model={dg.MODEL}" and "gap=" not in p and "another" not in p
         and len(r) == 1 and r[0]["answer"]["gap"]["title"].startswith("Table 2") and r[0]["answer"]["gap"]["kind"] == "tl6"
         and r[0]["answer"]["terms"]["points"] == 30 and r[0]["lease_len_s"] == 1800 and r[0]["class"] == "ok" and r[0]["http"] == "200", e, f"{a} {p}")


def n3():
    e, g = world("n3")
    e.answers.append(("200", json.dumps({"lease": {"id": "C1"}, "gap": {"id": "L-meta-1"}}))); c = g.request("claim", "L-meta-1", None, "infra")
    e.answers.append(ok_body(e)); e.T[0] += 40; a = ask(g); p = e.sent[-1][1]
    held1 = "&another=1" in p
    for i, gid in enumerate(("L-meta-2", "L-meta-3")):
        e.answers.append(("200", json.dumps({"lease": {"id": f"C{i + 2}"}, "gap": {"id": gid}}))); g.request("claim", gid, None, "infra")
    n = len(e.sent); e.T[0] += 40; b = ask(g)
    case("N3 another=1 when holding, refused at 3 held", c.startswith("lease L-meta-1 ok") and a.startswith("ask ok") and held1 and b == "ask held4" and len(e.sent) == n, e, f"{a} {b} {p}")


def n4():
    e, g = world("n4"); e.answers.append(("200", json.dumps({"lease": {"id": "C1"}, "gap": {"id": "L-meta-1"}})))
    g.request("claim", "L-meta-1", None, "infra"); e.answers.append(ok_body(e)); e.T[0] += 31; ask(g)
    e.answers.append(("200", json.dumps({"lease": {"id": "C2"}, "gap": {"id": "L-meta-2"}}))); g.request("claim", "L-meta-2", None, "infra")
    ts = [t for t, _ in e.sent]; gaps = [b - a for a, b in zip(ts, ts[1:])]
    case("N4 spacing shared with claims", len(ts) == 3 and min(gaps) >= dg.GAP_S - 0.01 and len(g.times) == 3, e, f"gaps {gaps} times {len(g.times)}")


def n5():
    e, g = world("n5"); e.answers.append(ok_body(e)); a = ask(g); e.T[0] += 10; b = ask(g)
    case("N5 two asks within 30 s: the second is early, nothing sent", a.startswith("ask ok") and b == "ask early" and len(e.sent) == 1, e, f"{a} {b}")


def n6():
    e, g = world("n6"); e.answers.append(("429", '{"error": "rate limit", "retry_after_s": 120}'))
    g.last_hdr = {"retry-after": "120"}; a = ask(g); er = recs(e, "gate-errors.jsonl")
    closed = g.state(force=True) != "open"
    e2, g2 = world("n6b"); g2.last_hdr = {"retry-after": "77"}; e2.answers.append(("429", "Too Many Requests")); c = g2.request("claim", "L-meta-1", None, "infra"); er2 = recs(e2, "gate-errors.jsonl")
    case("N6 429 closes the gate; body and Retry-After logged (ask and claim)",
         a == "ask closed" and closed and er and er[0]["http"] == "429" and "rate limit" in er[0]["body"] and er[0]["retry_after"] == "120"
         and c == "lease L-meta-1 closed" and er2 and er2[0]["body"] == "Too Many Requests" and er2[0]["retry_after"] == "77", e, f"{a} {er} {er2}")


def n7():
    e, g = world("n7"); e.answers.append(("200", json.dumps({"gap": None, "note": "Nothing is free right now.", "retry_after_s": 30}))); a = ask(g)
    case("N7 empty answer: ask empty 30, the gate stays open", a == "ask empty 30" and g.state(force=True) == "open", e, a)


def n8():
    e, g = world("n8"); e.answers.append(("200", json.dumps({"gap": None, "note": "You are asking again and again. Please slow down."}))); a = ask(g)
    e2, g2 = world("n8b"); e2.answers.append(("200", json.dumps({"surprise": True}))); b = ask(g2)
    e3, g3 = world("n3c"); e3.answers.append(("200", json.dumps({"gap": dict(GAP, id="bad id"), "lease": {"id": "X"}}))); c = ask(g3)
    case("N8 warning text, unknown shape and a foreign id are hard stops",
         a == "ask closed" and b == "ask closed" and c == "ask closed" and all(x.state(force=True) != "open" for x in (g, g2, g3)), e, f"{a} {b} {c}")


def n9():
    e, g = world("n9"); e.answers.append(ok_body(e)); ask(g); n = len(e.sent)
    c = g.request("claim", "L-meta-47116", None, "infra")
    g2 = e.gate(); g2.state(force=True); c2 = g2.request("claim", "L-meta-47116", None, "infra")
    case("N9 the asked id is spent (also after a restart)", c == "lease L-meta-47116 ok LID-ASK" and c2 == c and len(e.sent) == n, e, f"{c} {c2}")


def n10():
    q = dg.parse("next pc 1800000100"); q2 = dg.parse("next"); q3 = dg.parse("claim L-meta-1 pc")
    e, g = world("n10"); e.answers.append(ok_body(e))
    a = dg.answer_bus(g, e.bus, "next pc %d" % int(e.T[0]), t_rx=e.T[0])
    pubs = [m for c, m in e.bus.pubs if c == "desk-rep"]
    src = open(PATH).read()
    case("N10 parse and bus route; the ref path refuses next",
         q == ("next", "next", None, "pc", 1800000100.0) and q2 and q2[0] == "next" and q3[0] == "claim" and a == "ask ok L-meta-47116 LID-ASK" and pubs == [a]
         and 'q[0] != "next"' in src, e, f"{q} {a} {pubs}")


def n11():
    e, g = world("n11"); e.answers.append(ok_body(e)); ask(g); e.T[0] += 31
    e.ref("deskgate/ask_on_tmp")                                # a different ref must not count
    r = dg._real_git("push", "-q", "origin", ":refs/heads/deskgate/ask_on"); gone = r.returncode == 0
    n = len(e.sent); a = ask(g)
    case("N11 switch removed: ask off, nothing sent", gone and a == "ask off" and len(e.sent) == n, e, a)


def n12():
    home = os.path.join(D, "n12home"); os.makedirs(home)
    open(os.path.join(home, "ask-once.used"), "w").write("1\n")
    tool = os.path.join(os.path.dirname(PATH), "deskask_once.py")
    r = subprocess.run([sys.executable, tool], env=dict(os.environ, DESKGATE_HOME=home), capture_output=True, text=True, timeout=30)
    t = open(tool).read()
    case("N12 hand tool: refused when used before; one publish, no loop", r.returncode == 2 and "REFUSED" in r.stdout and t.count('"pub"') == 1
         and "while " not in t and "retry" not in t.lower().replace("no retry", ""), None, r.stdout.strip()[:80])


def n13():
    s = open(PATH).read()
    ops = set(re.findall(r'op == "(\w+)"', s)) | set(re.findall(r'op in \(([^)]*)\)', s) and [])
    case("N13 default off, floor 10, no op besides next added", dg.GAP_S >= 10.0 and dg.ASK_REF == "deskgate/ask_on" and dg.ASK_GAP_S == 30.0
         and dg.ASK_MAX_HELD == 3 and not any(x in s for x in ('op == "ask"', 'op == "beat"', 'op == "status_post"')), None, f"gap {dg.GAP_S}")


for fn in (n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13):
    try:
        fn()
    except Exception as x:
        RESULTS.append(False); print(f"FAIL {fn.__name__}: error {type(x).__name__}: {str(x)[:160]}")
n_fail = RESULTS.count(False)
print(f"{'ALL PASS' if not n_fail else f'{n_fail} FAIL'} {len(RESULTS)} cases, {os.path.basename(PATH)} sha256 "
      + subprocess.run(["sha256sum", PATH], capture_output=True, text=True).stdout.split()[0][:16])
sys.exit(1 if n_fail else 0)
