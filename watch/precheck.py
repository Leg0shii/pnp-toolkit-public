#!/usr/bin/env python3
"""precheck.py <key> <sha>: run the OFFICIAL checker on one pre-proof before its step is posted (project policy
2026-11-25: pre-run the checker on queued pre-proofs; when the step is posted the watcher submits on the fast gate
only, and a later CI failure gets a fix pushed to that PR).

The pre-proof's last theorem `PEqualNP.Outside.Pre : <stmt> := by ...` is renamed to the module of its own helper
namespace, PEqualNP.Outside.Pre_<key>, and checked with that statement text in kind `check` (gen/ocheck.sh: anon-RSS
cap, 2 cores, serialised with every other checker run on the PC by its locks). One line per result goes to
$WATCH_HOME/precheck.json (key -> {sha, verdict, seconds, peak}) and to watch.log."""
import json, os, re, subprocess, sys, time

TK = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HOME = os.environ.get("WATCH_HOME", os.path.expanduser("~/pnp-desk/watch"))
sys.path.insert(0, os.path.join(TK, "watch", "families"))
import preproof  # noqa: E402  (for _stmt_of)


def log(*a):
    line = time.strftime("%Y-%m-%d %H:%M:%S ") + " ".join(str(x) for x in a)
    with open(os.path.join(HOME, "watch.log"), "a") as f:
        f.write(line + "\n")


def record(key, entry):
    p = os.path.join(HOME, "precheck.json")
    d = json.load(open(p)) if os.path.exists(p) else {}
    d[key] = entry
    with open(p + ".tmp", "w") as f:
        json.dump(d, f, indent=1)
    os.replace(p + ".tmp", p)


def main():
    import fcntl
    lk = open(os.path.join(HOME, "precheck.lock"), "w")
    try:
        fcntl.flock(lk, fcntl.LOCK_EX | fcntl.LOCK_NB)      # one precheck at a time, across watcher re-execs
    except OSError:
        return
    key, sha = sys.argv[1], sys.argv[2]
    mod = "Pre_" + key.replace("-", "_")
    subprocess.run(["git", "-C", TK, "fetch", "-q", "origin", sha], capture_output=True, timeout=300)
    txt = subprocess.run(["git", "-C", TK, "show", f"{sha}:preproof/{key}.lean"], capture_output=True, text=True).stdout
    st, head = preproof._stmt_of(txt) if txt else (None, None)
    if not st:
        record(key, {"sha": sha, "verdict": "NOSTMT", "t": time.time()})
        log("PRECHECK", key, "NOSTMT")
        return
    body = txt[txt.find(":= by", head.end()):]
    src = txt[:head.start()] + f"theorem PEqualNP.Outside.{mod} :\n    {st.strip()} {body}"
    d = os.path.join(HOME, "precheck", key)
    os.makedirs(d, exist_ok=True)
    with open(os.path.join(d, mod + ".lean"), "w") as f:
        f.write(src if src.endswith("\n") else src + "\n")
    with open(os.path.join(d, "stmt.txt"), "w") as f:
        f.write(st.strip())
    t0 = time.time()
    tag = "precheck_" + key
    subprocess.run([os.path.join(TK, "gen", "ocheck.sh"), os.environ.get("PRE_CHECK_CAP", "8.5"), tag,
                    f"lean/PEqualNP/Outside/{mod}.lean", os.path.join(d, "stmt.txt"), os.path.join(d, mod + ".lean")],
                   cwd=os.path.join(TK, "gen"), capture_output=True, text=True, timeout=3600)
    out = open(os.path.join(TK, "gen", "mem", tag + ".out")).read() if os.path.exists(
        os.path.join(TK, "gen", "mem", tag + ".out")) else ""
    err = open(os.path.join(TK, "gen", "mem", tag + ".err")).read() if os.path.exists(
        os.path.join(TK, "gen", "mem", tag + ".err")) else ""
    v = next((l.split()[0] for l in reversed(out.splitlines()) if re.match(r"^(ACCEPTED|REJECTED|FAULT)", l)), "NOVERDICT")
    el = re.findall(r"Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): (\S+)", err)
    pk = re.findall(r"peak anon ([\d.]+) GB", err)
    record(key, {"sha": sha, "verdict": v, "elapsed": el[-1] if el else None, "peak_anon_gb": pk[-1] if pk else None,
                 "wall_s": round(time.time() - t0), "t": time.time()})
    log("PRECHECK", key, v, "elapsed", el[-1] if el else "?", "peak", (pk[-1] + " GB") if pk else "?")


if __name__ == "__main__":
    main()
