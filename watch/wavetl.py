"""wavetl.py: wave timeline from watch.log. A posting wave = NEW lines with gaps of at most WAVE_GAP seconds between
consecutive posts (default 300) and at least WAVE_MIN steps (default 20). Per wave, seconds after the first post:
first job (BG-START, or the start of a foreground GEN), first file (GEN), first PR, 10th / 100th PR (SUBMIT with a URL),
and counts. Used by watch.py push_status() (status/alerts, alerts.md); also a CLI:
    python3 watch/wavetl.py [watch.log] [max waves]"""
import os, re, sys, time

GAP = float(os.environ.get("WAVE_GAP", "300"))
MIN = int(os.environ.get("WAVE_MIN", "20"))
_L = re.compile(r"^(\d{4}-\d\d-\d\d \d\d:\d\d:\d\d) (NEW|BG-START|GEN|SUBMIT) (\S+)(.*)$")


def _t(s):
    return time.mktime(time.strptime(s, "%Y-%m-%d %H:%M:%S"))


def parse(lines):
    new, job, gen, sub = {}, {}, {}, {}
    for l in lines:
        m = _L.match(l)
        if not m:
            continue
        t, kind, gid, rest = _t(m.group(1)), m.group(2), m.group(3), m.group(4)
        if kind == "NEW":
            new.setdefault(gid, t)
        elif kind == "BG-START":
            job.setdefault(gid, t)
        elif kind == "GEN":
            gen.setdefault(gid, t)
            if "(background)" not in rest:           # foreground: the job started secs before the GEN line
                s = re.match(r"\s+\S+\s+([0-9.]+)s", rest)
                job.setdefault(gid, t - float(s.group(1)) if s else t)
        elif kind == "SUBMIT" and "https://" in rest:
            sub.setdefault(gid, t)
    return new, job, gen, sub


def waves(lines):
    new, job, gen, sub = parse(lines)
    ev = sorted((t, g) for g, t in new.items())
    out, cur = [], []
    for t, g in ev:
        if cur and t - cur[-1][0] > GAP:
            out.append(cur); cur = []
        cur.append((t, g))
    if cur:
        out.append(cur)
    res = []
    for w in out:
        if len(w) < MIN:
            continue
        ids = [g for _, g in w]; t0 = w[0][0]
        nums = sorted(int(x) for x in (re.sub(r"\D", "", g.rsplit("-", 1)[-1]) for g in ids) if x)
        rel = lambda d: sorted(d[g] - t0 for g in ids if g in d)
        j, f, p = rel(job), rel(gen), rel(sub)
        nth = lambda a, n: round(a[n - 1]) if len(a) >= n else None
        res.append({"seen": time.strftime("%H:%M:%S", time.localtime(t0)), "steps": len(ids),
                    "ids": f"{nums[0]}-{nums[-1]}" if nums else "", "post_span": round(w[-1][0] - t0),
                    "first_job": nth(j, 1), "first_file": nth(f, 1), "files": len(f),
                    "first_pr": nth(p, 1), "pr10": nth(p, 10), "pr100": nth(p, 100), "prs": len(p)})
    return res


def md(lines, last=12):
    ws = waves(lines)[-last:]
    out = ["# Wave timeline (PC watcher, local time; seconds after the first post of the wave)", "",
           f"wave = posts with gaps <= {GAP:.0f} s, at least {MIN} steps. job = BG-START or start of a foreground "
           "generation/store lookup; file = GEN; PR = SUBMIT with a URL.", "", "```",
           "seen      steps ids          span  1st-job 1st-file files  1st-PR 10th-PR 100th-PR  PRs"]
    f = lambda v: "-" if v is None else str(v)
    for w in ws:
        out.append(f"{w['seen']}  {w['steps']:5} {w['ids']:12} {w['post_span']:5} {f(w['first_job']):>8} "
                   f"{f(w['first_file']):>8} {w['files']:5} {f(w['first_pr']):>7} {f(w['pr10']):>7} {f(w['pr100']):>8} {w['prs']:4}")
    return "\n".join(out + ["```", ""])


if __name__ == "__main__":
    p = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.environ.get("WATCH_HOME", os.path.expanduser("~/pnp-desk/watch")), "watch.log")
    with open(p, errors="replace") as fh:
        print(md(fh.readlines(), int(sys.argv[2]) if len(sys.argv) > 2 else 50))
