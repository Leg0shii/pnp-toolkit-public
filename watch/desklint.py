#!/usr/bin/env python3
"""desklint.py [DIR ...]: GATEWAY v1 (Lead 16:50 UTC 26 Nov, team/lead/GATEWAY.md section 3): ONLY watch/deskgate.py may
name the desk host. Exit 1 if any other code file
  - names a desk-host URL (https://pequalnp.com..., www.pequalnp.com, pequalnp.com/desk), or
  - builds a desk action path ("next?...have=", "release?lease=", "beat?lease=", "submit?") outside the gate client
    watch/watch.py _desk(), which only publishes `claim <id>` / `release <id> <lease>` on the bus channel desk-req.
The data mirror (data.pequalnp.com) is allowed anywhere.
Default scan: this toolkit and /mnt/project-files/team (code files only). Extra DIRs (the fork checkout) too."""
import os, re, sys

TK = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
GATE = {"watch/deskgate.py", "watch/desklint.py"}  # the one door (and this file's own patterns)
CLIENT = {"watch/watch.py"}                        # gate client: action paths are parsed into bus requests
HOST = re.compile(r"https?://(www\.)?pequalnp\.com(?![\w.-])|(?<![\w.-])(www\.)?pequalnp\.com/desk")
ACT = re.compile(r"[\"'](next\?[^\"']*have=|release\?lease=|beat\?lease=|submit\?)")
EXT = (".py", ".sh", ".mjs", ".js", ".ts", ".yml", ".yaml")
SKIP = {".git", "node_modules", "__pycache__", ".lake", "archive"}


def scan(root, maxfiles=20000):
    bad = []; n = 0
    for d, ds, fs in os.walk(root):
        ds[:] = [x for x in ds if x not in SKIP]
        for f in fs:
            if not f.endswith(EXT):
                continue
            n += 1
            if n > maxfiles:
                return bad, n
            p = os.path.join(d, f); rel = os.path.relpath(p, root)
            if root == TK and rel in GATE:
                continue
            try:
                txt = open(p, errors="replace").read()
            except OSError:
                continue
            for i, line in enumerate(txt.splitlines(), 1):
                if HOST.search(line):
                    bad.append(f"{p}:{i}: names the desk host (only deskgate.py may): {line.strip()[:120]}")
                elif ACT.search(line) and not (root == TK and rel in CLIENT):
                    bad.append(f"{p}:{i}: desk action path outside deskgate: {line.strip()[:120]}")
    return bad, n


if __name__ == "__main__":
    roots = [TK] + sys.argv[1:]
    if os.path.isdir("/mnt/project-files/team") and "/mnt/project-files/team" not in roots:
        roots.append("/mnt/project-files/team")
    allbad = []
    for r in roots:
        b, n = scan(r)
        print(f"desklint: {r}: {n} files, {len(b)} desk-host finding(s)")
        allbad += b
    for b in allbad:
        print("  DESK", b)
    sys.exit(1 if allbad else 0)
