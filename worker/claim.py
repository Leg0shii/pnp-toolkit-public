#!/usr/bin/env python3
"""claim.py: pick and lock a step for an AI worker (cloud or PC), with no desk lease.

  python3 claim.py next [--skip-weight5]    pick the freshest candidate, race-check it, lock it; prints the gap row as JSON
  python3 claim.py release L-meta-N         drop our lock (do this when giving up)
  python3 claim.py list                     show our current locks
  python3 claim.py pre                      pick and lock a hypothesis of an open reduction PR (prove ahead)

Candidate = nobody holds it at the desk, no PR open on it, weight > 1, no direct PR in GitHub
(project rule). The lock is a branch claim/L-meta-N in pnp-toolkit: creating a branch
that already exists is refused by git, so two of our workers never take the same step.
A lock older than LOCK_TTL hours is treated as dead and can be taken over.
"""
import json, os, re, subprocess, sys, time

TK = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
GAPS = "https://data.pequalnp.com/data/desk/gaps.json"
LOCK_TTL = 2.0


def curl_json(url):
    return json.loads(subprocess.run(["curl", "-sSf", "--max-time", "120", url], capture_output=True, text=True, check=True).stdout)


def git(*a, check=True):
    return subprocess.run(["git", "-C", TK, *a], capture_output=True, text=True, check=check)


def locks():
    out = git("ls-remote", "origin", "refs/heads/claim/*").stdout
    return {l.split("refs/heads/claim/")[1]: l.split()[0] for l in out.splitlines() if "refs/heads/claim/" in l}


def lock(gid, over=None, msg="claim"):
    """Create claim/<gid>; with over=<sha>, replace that exact commit (atomic via --force-with-lease)."""
    tree = subprocess.run(["git", "-C", TK, "mktree"], input="", capture_output=True, text=True, check=True).stdout.strip()
    c = subprocess.run(["git", "-C", TK, "-c", "user.name=Leg0shii", "-c", "user.email=46093332+Leg0shii@users.noreply.github.com",
                        "commit-tree", tree, "-m", f"{msg} {gid} {time.time():.0f} {os.uname().nodename}"],
                       capture_output=True, text=True, check=True).stdout.strip()
    lease = [f"--force-with-lease=refs/heads/claim/{gid}:{over}"] if over else []
    r = git("push", "-q", *lease, "origin", f"{c}:refs/heads/claim/{gid}", check=False)
    return r.returncode == 0


def lock_info(sha):
    """(released?, age in hours) of a claim commit. The cloud git proxy refuses branch deletion,
    so a release is a new commit whose message starts with 'released'."""
    git("fetch", "-q", "--depth", "1", "origin", sha, check=False)
    msg = git("log", "-1", "--format=%s", sha, check=False).stdout.split()
    try:
        return msg[0] == "released", (time.time() - float(msg[2])) / 3600
    except Exception:
        return False, 0.0


def skip_ids():
    """worker/skip.txt: step ids another thread of ours owns (one per line, # comments). Skipped as
    steps AND as parents of reduction hypotheses."""
    p = os.path.join(TK, "worker", "skip.txt")
    git("pull", "-q", "--rebase", "origin", "main", check=False)
    if not os.path.exists(p):
        return set()
    return {l.split("#")[0].strip() for l in open(p) if l.split("#")[0].strip()}


def race_clear(gid):
    r = subprocess.run([sys.executable, "-I", os.path.join(TK, "survey", "survey.py"), "check", gid], capture_output=True, text=True)
    if r.returncode == 0:
        return not json.loads(r.stdout)["blocking_direct_prs"]
    # cloud sessions have no GraphQL: REST search on titles (the PC watcher re-checks by files before any PR)
    r = subprocess.run(["gh", "api", "-X", "GET", "search/issues", "-f",
                        f"q=repo:open-goat/pequalnp-proofs is:pr {gid} in:title", "--jq",
                        ".items[] | [.title, .state, (.pull_request.merged_at // \"\")] | @tsv"],
                       capture_output=True, text=True)
    if r.returncode:
        return False
    for line in r.stdout.splitlines():
        title, state, merged = (line.split("\t") + ["", "", ""])[:3]
        if title.strip() == gid and (state == "open" or merged):
            return False
    return True


def main():
    cmd = sys.argv[1] if len(sys.argv) > 1 else "next"
    if cmd == "release":
        sha = locks().get(sys.argv[2])
        ok = bool(sha) and lock(sys.argv[2], over=sha, msg="released")
        print("released" if ok else "release failed", sys.argv[2]); return
    if cmd == "list":
        print(json.dumps(locks(), indent=1)); return
    if cmd == "pre":
        return pre()
    gaps = curl_json(GAPS)["gaps"]
    # 16:00 pause (Lead condition 2): no desk/status read here; gaps.json carries held_now / holders_now
    held = {g["id"]: (1 if g.get("held_now") or (g.get("holders_now") or 0) > 0 else 0) for g in gaps}
    mine = locks()
    skip5 = "--skip-weight5" in sys.argv
    cands = [g for g in gaps if held.get(g["id"], 1) == 0 and not g.get("pr_open") and not g.get("pr_numbers")
             and (g.get("weight") or 0) > (5 if skip5 else 1)]
    # freshest first: posted most recently = highest number; races are won in the first minutes
    cands.sort(key=lambda g: -int(re.findall(r"\d+", g["id"])[-1]))
    skip = skip_ids()
    cands = [g for g in cands if g["id"] not in skip]
    for g in cands[:40]:
        gid = g["id"]
        over = None
        if gid in mine:
            released, age = lock_info(mine[gid])
            if not released and age < LOCK_TTL:
                continue
            over = mine[gid]
        if not race_clear(gid):
            continue
        if lock(gid, over=over):
            print(json.dumps(g, ensure_ascii=False)); return
    print(json.dumps({"none": True, "candidates": len(cands)}))


def pre():
    """Pick a hypothesis of an open reduction PR (a step that will be posted if the reduction is
    accepted), lock it as claim/pre-<key>, print it. Prefers reductions whose parent step is still
    posted, and short statements."""
    idx_path = os.path.join(TK, "pre", "index.json")
    if not os.path.exists(idx_path) or time.time() - os.path.getmtime(idx_path) > 600:
        subprocess.run([sys.executable, os.path.join(TK, "pre", "scrape.py"), "--out", idx_path], check=True)
    idx = json.load(open(idx_path))
    posted = {g["id"] for g in curl_json(GAPS)["gaps"]}
    done = set(git("ls-remote", "origin", "refs/heads/preproof/*").stdout.replace("refs/heads/preproof/", " ").split()[1::2])
    mine = locks()
    skip = skip_ids()
    items = [e for e in idx.values() if e["parent"] in posted and e["key"] not in done and e["parent"] not in skip]
    # identical statements appear in many reduction PRs: one pre-proof covers them all
    # (the watcher matches by statement, not by key)
    norm = lambda e: re.sub(r"\s+", " ", e["stmt"]).strip()
    taken = {norm(e) for e in idx.values() if e["key"] in done or ("pre-" + e["key"]) in mine}
    seen, uniq = set(), []
    for e in items:
        t = norm(e)
        if t in taken or t in seen:
            continue
        seen.add(t); uniq.append(e)
    items = uniq
    items.sort(key=lambda e: (e["verdict"] != "accepted", len(e["stmt"])))
    for e in items[:60]:
        lk = "pre-" + e["key"]
        over = None
        if lk in mine:
            released, age = lock_info(mine[lk])
            if not released and age < LOCK_TTL:
                continue
            over = mine[lk]
        if lock(lk, over=over):
            e["skeleton"] = e["prelude"] + "\n\ntheorem PEqualNP.Outside.Pre :\n" + e["stmt"] + " := by\n  sorry\n"
            print(json.dumps(e, ensure_ascii=False)); return
    print(json.dumps({"none": True, "items": len(items)}))


if __name__ == "__main__":
    main()
