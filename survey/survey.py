import json, re, subprocess, sys, collections, urllib.request

REPO = "open-goat/pequalnp-proofs"
GAPS = "https://data.pequalnp.com/data/desk/gaps.json"
FAMILIES = [
    ("pm0-firstgate", r"^Petersen graph minus a vertex: no AND, OR"),
    ("pm0", r"^Petersen graph minus a vertex: no circuit"),
    ("fano", r"^Fano plane"),
    ("G11", r"^The \d+-vertex graph G"),
    ("petersen19", r"^Petersen graph: no circuit"),
    ("heawood", r"Heawood"),
    ("cubic", r"^Cubic piece"),
]


def core(title):
    neg = title.startswith("It is false that")
    t = re.sub(r"^It is false that: ", "", title)
    depth = len(re.findall(r"[Aa] step toward: ", t))
    t = re.sub(r"^([Aa] step toward: )+", "", t)
    return neg, depth, t


def open_prs():
    out = subprocess.run(["gh", "pr", "list", "--repo", REPO, "--state", "all", "--limit", "100000",
                          "--json", "number,title,state"], capture_output=True, text=True, check=True).stdout
    direct, mentioned = collections.defaultdict(list), collections.defaultdict(list)
    for p in json.loads(out):
        if p["state"] == "CLOSED":
            continue
        for n in re.findall(r"L-meta-(\d+)", p["title"]):
            mentioned[n].append(p["number"])
            if re.fullmatch(r"\s*L-meta-%s\s*" % n, p["title"]):
                direct[n].append(p["number"])
    return direct, mentioned


SIZE_LIMIT = 524288   # CI rejects any Lean file over this, so such a rival PR cannot merge


def step_file_re(step_id):
    """Direct-proof paths for a step: L_<id>.lean, or a value step's V_<id>__k<K>.lean."""
    mod = step_id.replace("-", "_")
    return re.compile(r"lean/PEqualNP/Outside/(%s|V%s__k\d+)\.lean" % (re.escape(mod), re.escape(mod[1:])))


def pr_accepted(number):
    """True = this rival PR holds the step. BACKUP SUBMIT rule (replaces the earlier rule): no blind
    backup PRs, so every open rival holds unless the intake bot's LAST verdict marks it invalid (REJECTED / REFUSED /
    FAULT); oversized rivals are released by pr_oversized. Any doubt (API error) = True, so the PR still blocks."""
    try:
        out = subprocess.run(["gh", "pr", "view", str(number), "--repo", REPO, "--json", "comments", "--jq",
                              "[.comments[].body | select(test(\"ACCEPTED|REJECTED|REFUSED|FAULT\"))] | last // \"\""],
                             capture_output=True, text=True, check=True, timeout=60).stdout
        return not re.search(r"REJECTED|REFUSED|FAULT", out)
    except Exception:
        return True


def pr_oversized(number, step_id):
    """True when every file of this PR that proves the step is over SIZE_LIMIT bytes (it will fail CI).
    Any doubt (API error, no matching file) = False, so the PR still blocks."""
    try:
        out = subprocess.run(["gh", "api", "--paginate", "repos/%s/pulls/%s/files" % (REPO, number), "--jq", ".[].filename"],
                             capture_output=True, text=True, check=True, timeout=60).stdout.split()
        paths = [x for x in out if step_file_re(step_id).fullmatch(x)]
        if not paths:
            return False
        for x in paths:
            sz = subprocess.run(["gh", "api", "repos/%s/contents/%s?ref=refs/pull/%s/head" % (REPO, x, number), "--jq", ".size"],
                                capture_output=True, text=True, check=True, timeout=60).stdout.strip()
            if int(sz) <= SIZE_LIMIT:
                return False
        return True
    except Exception:
        return False


def race_check(step_id):
    """Exact check by FILES: a direct proof adds lean/PEqualNP/Outside/L_<id>.lean; a reduction adds R_<id>_<n>.lean.
    Titles are not trusted (reductions often carry the bare step id as title)."""
    n = step_id.split("-")[-1]
    mod = step_id.replace("-", "_")
    out = subprocess.run(["gh", "pr", "list", "--repo", REPO, "--state", "all", "--search", n, "--limit", "200",
                          "--json", "number,state,files,title,author"], capture_output=True, text=True, check=True).stdout
    direct, reductions, other = [], [], []
    for p in json.loads(out):
        paths = [f["path"] for f in p["files"]]
        tag = {"number": p["number"], "state": p["state"], "ours": (p.get("author") or {}).get("login") == "Leg0shii"}
        if any(step_file_re(step_id).fullmatch(x) for x in paths):
            direct.append(tag)
        elif any(re.fullmatch(r"lean/PEqualNP/Outside/R_%s_\d+\.lean" % re.escape(mod[2:]), x) for x in paths):
            reductions.append(tag)
        elif re.search(r"(^|[^0-9])%s([^0-9]|$)" % n, p["title"]):
            other.append(tag)
    # a direct PR that is CLOSED without merge (e.g. a FAULT someone gave up on) does not block us
    # an OPEN direct PR whose proof file is over the CI size limit cannot merge either: not a hold
    # rule: an OPEN rival blocks only once CI has ACCEPTED it (and it is within the size limit)
    for d in direct:
        if d["state"] == "OPEN" and not d.get("ours"):
            d["accepted"] = pr_accepted(d["number"])
            d["oversized"] = pr_oversized(d["number"], step_id) if d["accepted"] else None
    blocking = [d for d in direct if d["state"] == "MERGED" or (d["state"] == "OPEN" and d.get("ours")) or
                (d["state"] == "OPEN" and d.get("accepted") and not d.get("oversized"))]
    return {"step": step_id, "blocking_direct_prs": blocking, "direct_prs": direct,
            "reductions": reductions, "other_prs": other}


def survey(families):
    gaps = json.load(urllib.request.urlopen(urllib.request.Request(GAPS, headers={"User-Agent": "pnp-toolkit"}), timeout=120))["gaps"]
    direct, mentioned = open_prs()
    rows = []
    for name, pat in families:
        for g in gaps:
            if "title" not in g:
                continue
            neg, depth, t = core(g["title"])
            if neg or not re.search(pat, t):
                continue
            n = g["id"].split("-")[-1]
            if direct.get(n):
                continue
            rows.append({"family": name, "id": g["id"], "depth": depth, "weight": g["weight"],
                         "untouched": not mentioned.get(n), "title": g["title"]})
    return rows


if __name__ == "__main__":
    if len(sys.argv) > 2 and sys.argv[1] == "check":
        print(json.dumps(race_check(sys.argv[2]), indent=1))
    else:
        wanted = set(sys.argv[1:])
        fams = [f for f in FAMILIES if not wanted or f[0] in wanted]
        rows = survey(fams)
        rows.sort(key=lambda r: (r["family"], not r["untouched"], -r["depth"]))
        for r in rows:
            print(f'{r["family"]}\t{r["id"]}\td{r["depth"]}\tw{r["weight"]}\t{"UNTOUCHED" if r["untouched"] else "reductions-only"}\t{r["title"][:120]}')
