#!/usr/bin/env python3
"""test_deskgate_v126.py <path/to/deskgate.py>: red team REVIEW-GATE-125 F3 (F1 and F2 are the red team's
fixtures/attack_v125.py). Reuses the W5 harness of test_deskgate_v121.py. No network, no desk host, no data host."""
import os, subprocess, sys
PATH = os.path.abspath(sys.argv[1])
TEST = os.path.join(os.path.dirname(os.path.abspath(__file__)), "test_deskgate_v121.py")
src = open(TEST).read().split("# ---- Y1:")[0]
sys.argv = [TEST, PATH]
exec(compile(src, TEST, "exec"))

# F3: answers cannot land (lease/* blocked) for 2 rounds -> ANSWER-PUSH-FAIL closes the gate; next claim not sent
e = Env("f3"); g = e.gate(bus=e.bus); e.T[0] += 20; e.open(); claim(g, 1)
hook = f"{e.d}/r.git/hooks/update"
open(hook, "w").write('#!/bin/sh\ncase "$1" in refs/heads/lease/*) exit 1;; esac\nexit 0\n'); os.chmod(hook, 0o755)
dg._real_git("push", "-q", "origin", f"{dg._marker('claim L-meta-50 cloud')}:refs/heads/gatereq/L-meta-50")
dg.refs_loop(g, once=True); e.T[0] += 3; dg.refs_loop(g, once=True); e.T[0] += 3
n = len(e.sent); a = claim(g, 51); st = g.state(force=True)
alert = any("ANSWER-PUSH-FAIL" in m for c, m in e.bus.pubs)
case("F3 answer push fails 2 rounds -> gate closed, next claim not sent", len(e.sent) == n and a.endswith(" closed")
     and st != "open", e, f"alert {'yes' if alert else 'no'}, next claim {a}, state {st}")
n_fail = RESULTS.count(False)
print(f"{'ALL PASS' if not n_fail else f'{n_fail} FAIL'} {len(RESULTS)} cases, {os.path.basename(PATH)} sha256 "
      + subprocess.run(["sha256sum", PATH], capture_output=True, text=True).stdout.split()[0][:16])
sys.exit(1 if n_fail else 0)
