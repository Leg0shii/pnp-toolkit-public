#!/usr/bin/env python3
"""deskask_once.py (v1.2.15, Lead 07:31 UTC 28 Nov): the hand tool. Sends exactly ONE `next` request to the running gate over
the team bus (channel desk-req) and prints the gate's answer line and the logged answer (gate-asks.jsonl). No loop, no retry,
no timer. It never talks to the desk itself: the gate decides (ask switch ref deskgate/ask_on, state, spacing, budget, hard
stop). A second use is refused until the marker file ~/.deskgate/ask-once.used is removed by hand.
  python3 watch/deskask_once.py [box]       box defaults to pc
Answers: `ask ok <gap id> <lease>` | `ask empty <s>` | `ask off` | `ask early` | `ask held<N>` | `ask closed` | `ask nobudget`."""
import json, os, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
BUS = os.path.join(HERE, "bus.py")
HOME = os.environ.get("DESKGATE_HOME") or os.path.expanduser("~/.deskgate")
WAIT_S = int(os.environ.get("DESKASK_WAIT_S", "150"))


def main(argv):
    box = argv[1] if len(argv) > 1 else "pc"
    marker = os.path.join(HOME, "ask-once.used")
    if os.path.exists(marker):
        print("REFUSED: a hand ask was already sent (%s exists); no loop, no retry" % marker)
        return 2
    os.makedirs(HOME, exist_ok=True)
    open(marker, "w").write("%d\n" % time.time())      # written BEFORE the send: a failed run is not retried either
    w = subprocess.Popen([sys.executable, BUS, "wait", "desk-rep", r"^ask ", str(WAIT_S)], stdout=subprocess.PIPE, text=True)
    time.sleep(2)                                       # let the subscription come up before the request goes out
    t0 = time.time()
    p = subprocess.run([sys.executable, BUS, "pub", "desk-req", "next %s %d" % (box, int(t0))], capture_output=True, text=True)
    if p.returncode:
        print("PUBLISH FAILED rc=%s %s" % (p.returncode, (p.stderr or p.stdout).strip()[:200]))
        w.kill()
        return 3
    try:
        out, _ = w.communicate(timeout=WAIT_S + 10)
    except subprocess.TimeoutExpired:
        w.kill(); out = ""
    line = (out or "").strip().splitlines()[-1] if (out or "").strip() else ""
    print("answer: %s   (%.1f s after the request)" % (line or "NONE within %d s" % WAIT_S, time.time() - t0))
    try:
        last = open(os.path.join(HOME, "gate-asks.jsonl")).read().strip().splitlines()[-1]
        r = json.loads(last)
        a = r.get("answer") or {}
        g = a.get("gap") if isinstance(a.get("gap"), dict) else {}
        print("logged: http=%s class=%s secs=%s lease_len_s=%s id=%s title=%r kind=%s terms=%s" % (
            r.get("http"), r.get("class"), r.get("secs"), r.get("lease_len_s"), g.get("id"), g.get("title"), g.get("kind"), json.dumps(a.get("terms"))))
    except (OSError, IndexError, ValueError):
        print("logged: no gate-asks.jsonl record (the gate sent nothing)")
    return 0 if line.startswith("ask ") else 4


if __name__ == "__main__":
    sys.exit(main(sys.argv))
