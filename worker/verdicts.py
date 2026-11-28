#!/usr/bin/env python3
"""verdicts.py: our open PRs whose verdict comment says REJECTED or FAULT (cloud-safe: REST search only).

  python3 worker/verdicts.py            one line per PR: number, step id, verdict words found

To fix one: `git fetch --depth 1 https://github.com/open-goat/pequalnp-proofs pull/<N>/head` in the
pequalnp-proofs tree, take the file, rerun `bash worker/ready.sh <id> <file>` to see the checker's
reason, fix it, then `bash worker/fixready.sh <id> <fixed file>`. The PC watcher pushes the fix as a
new commit to the same PR (policy: open first, fix in the same PR)."""
import json, subprocess
seen = {}
for word in ("REJECTED", "FAULT"):
    r = subprocess.run(["gh", "api", "-X", "GET", "search/issues", "--paginate", "-f", "per_page=100", "-f",
                        f"q=repo:open-goat/pequalnp-proofs is:pr is:open author:Leg0shii {word} in:comments",
                        "--jq", ".items[] | [.number, .title] | @tsv"], capture_output=True, text=True)
    for line in r.stdout.splitlines():
        n, t = line.split("\t", 1)
        seen.setdefault(n, [t, []])[1].append(word)
for n, (t, w) in sorted(seen.items()):
    print(n, t, "+".join(w))
