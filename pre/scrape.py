#!/usr/bin/env python3
"""scrape.py: read the hypotheses of OPEN reduction pull requests = the steps the desk will post
when those reductions are accepted. Works in the cloud (REST search + git fetch of pull/N/head).

  python3 pre/scrape.py [--out pre/index.json]

Each entry: key "<pr>-<R file stem>-<k>" (e.g. 13299-meta_8247_1-2), pr, author, rfile, parent (L-meta-X), k (hypothesis position, 1-based),
n (number of hypotheses), name (binder name), stmt (hypothesis type text, as written), prelude (the
R file's import and open lines), first_seen, verdict ("accepted" if an ACCEPTED comment exists).
stmt keeps its original column (leading spaces), so a pre-proof is
`<prelude>\n\ntheorem <some name> :\n<stmt> := by ...` (statement on its own lines).
"""
import json, os, re, subprocess, sys, time

UP = "https://github.com/open-goat/pequalnp-proofs"
REPO = os.environ.get("PNP_TREE", "/home/user/pequalnp-proofs")
TK = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
R_RE = re.compile(r"^lean/PEqualNP/Outside/R_([a-z0-9]+)_(\d+)_(\d+)\.lean$")


def sh(*a, **kw):
    return subprocess.run(a, capture_output=True, text=True, **kw)


def search(q):
    """All results of an issue search. The API stops at 1000 results per query, so walk back in
    created-date windows (newest first) until a window holds fewer than 1000."""
    items, seen, upper = [], set(), None
    while True:
        qq = q + (f" created:<={upper}" if upper else "")
        batch, page = [], 1
        while True:
            r = sh("gh", "api", "-X", "GET", "search/issues", "-f", f"q={qq}", "-f", "sort=created", "-f", "order=desc",
                   "-f", "per_page=100", "-f", f"page={page}")
            if r.returncode:
                raise RuntimeError(r.stderr[:300])
            d = json.loads(r.stdout)
            batch += d["items"]
            if len(d["items"]) < 100 or page >= 10:
                break
            page += 1
            time.sleep(2)
        new = [it for it in batch if it["number"] not in seen]
        for it in new:
            seen.add(it["number"])
        items += new
        if len(batch) < 1000 or not new:
            return items
        upper = batch[-1]["created_at"]
        time.sleep(2)


def theorem_parts(src):
    """(prelude, [(name, type)], conclusion) of the one theorem in an R file, by bracket matching."""
    lines = src.split("\n")
    prelude = [l for l in lines if re.match(r"^(import|open)\b", l)]
    m = re.search(r"^theorem\s+\S+", src, re.M)
    if not m:
        return None
    i, s, hyps = m.end(), src, []
    while True:
        while i < len(s) and s[i].isspace():
            i += 1
        if i < len(s) and s[i] == "(":
            depth, j = 0, i
            while j < len(s):
                c = s[j]
                if c in "([{⟨":
                    depth += 1
                elif c in ")]}⟩":
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            inner = s[i + 1:j]
            mm = re.match(r"\s*([^\s:()]+)\s*:\s*(.*)\Z", inner, re.S)
            if not mm:
                return None
            start = i + 1 + mm.start(2)
            col = start - (s.rfind("\n", 0, start) + 1)
            # keep the original columns: layout-sensitive `let` blocks break if continuation lines move
            hyps.append((mm.group(1), " " * col + mm.group(2).rstrip()))
            i = j + 1
            continue
        break
    if i >= len(s) or s[i] != ":":
        return None
    k = s.find(":= by", i)
    concl = s[i + 1:k].strip() if k > 0 else None
    return "\n".join(prelude), hyps, concl


def main():
    out = sys.argv[sys.argv.index("--out") + 1] if "--out" in sys.argv else os.path.join(TK, "pre", "index.json")
    old = json.load(open(out)) if os.path.exists(out) else {}
    prs = search("repo:open-goat/pequalnp-proofs is:pr is:open")
    accepted = {it["number"] for it in search("repo:open-goat/pequalnp-proofs is:pr is:open ACCEPTED in:comments")}
    nums = [p["number"] for p in prs]
    authors = {p["number"]: p["user"]["login"] for p in prs}
    # one fetch for all heads; depth 1 keeps it small (objects shared with main)
    for chunk in range(0, len(nums), 60):
        specs = [f"+pull/{n}/head:refs/pr/{n}" for n in nums[chunk:chunk + 60]]
        sh("git", "-C", REPO, "fetch", "-q", "--depth", "2", UP, *specs, timeout=900)
    sh("git", "-C", REPO, "fetch", "-q", "--depth", "1", UP, "main:refs/remotes/up/main", timeout=600)
    in_main = set(sh("git", "-C", REPO, "ls-tree", "--name-only", "up/main", "lean/PEqualNP/Outside/").stdout.split())
    idx, now = {}, time.time()
    for n in nums:
        # only what the PR's last commit adds or changes: a PR branch based on an older main still
        # carries R files that main has since dropped, and those are not this PR's reduction
        files = sh("git", "-C", REPO, "diff", "--name-only", "--diff-filter=AM", f"refs/pr/{n}~1", f"refs/pr/{n}",
                   "--", "lean/PEqualNP/Outside/").stdout.split()
        for f in files:
            m = R_RE.match(f)
            if not m or f in in_main:
                continue
            src = sh("git", "-C", REPO, "show", f"refs/pr/{n}:{f}").stdout
            parts = theorem_parts(src)
            if not parts:
                continue
            prelude, hyps, concl = parts
            parent = f"L-{m.group(1)}-{m.group(2)}"
            for k, (name, typ) in enumerate(hyps, 1):
                stem = f[len("lean/PEqualNP/Outside/R_"):-len(".lean")]      # e.g. meta_8247_1
                key = f"{n}-{stem}-{k}"   # one PR can hold several R files
                idx[key] = {"key": key, "pr": n, "author": authors[n], "rfile": f, "parent": parent, "k": k,
                            "n": len(hyps), "name": name, "stmt": typ, "prelude": prelude,
                            "first_seen": old.get(key, {}).get("first_seen", now),
                            "verdict": "accepted" if n in accepted else "pending"}
    with open(out + ".tmp", "w") as fo:
        json.dump(idx, fo, ensure_ascii=False, indent=0)
    os.replace(out + ".tmp", out)
    acc = sum(1 for e in idx.values() if e["verdict"] == "accepted")
    print(f"{len(nums)} open PRs, {len({e['pr'] for e in idx.values()})} reduction PRs, {len(idx)} future steps ({acc} from ACCEPTED reductions)")


if __name__ == "__main__":
    main()
