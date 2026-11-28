"""pre4.py OUT_DIR [workers] [lo hi]: pre-solve HasCircuitSize 4 value steps for every table T (0..65535), kmax 6.
Writes OUT_DIR/index.jsonl ({"T", "K" or null, "bytes", "secs"}) and OUT_DIR/f/<T>.lean.xz, the finished file for the
placeholder step L-meta-999999 (module V_meta_999999__kK; the watcher swaps in the real id). Resumable."""
import sys, os, json, time, lzma, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multiprocessing import Pool
PH = "L-meta-999999"

def rep(T):
    """The desk posts only the least table under input permutation (w6: all 266 posted tables are such reps),
    so 3,984 tables cover every posting. Bit r of T is the value at input r = (x0, x1, x2, x3) bits of r."""
    import itertools
    best = T
    for p in itertools.permutations(range(4)):
        U = 0
        for r in range(16):
            if (T >> r) & 1:
                U |= 1 << sum(((r >> i) & 1) << p[i] for i in range(4))
        best = min(best, U)
    return best


def one(T):
    import vcirc
    d = tempfile.mkdtemp(prefix="p4-")
    t = time.time()
    try:
        p, info = vcirc.generate(T, 6, PH, d)
    except Exception as e:
        p, info = None, repr(e)[:100]
    rec = {"T": T, "K": None, "secs": round(time.time() - t, 2)}
    if p:
        data = open(p, "rb").read()
        rec.update(K=info[0], bytes=len(data))
        with open(os.path.join(OUT, "f", f"{T}.lean.xz"), "wb") as f:
            f.write(lzma.compress(data, preset=9))
        os.remove(p)
    else:
        rec["why"] = info
    os.rmdir(d)
    return rec

def export(src, dst):
    """src (this script's OUT) -> dst in the watcher's cache layout (watch/families/value.py): index.json
    {"circ_<T>": {"K", "bytes"} | {"none": why}} and circ_<T>.lean.xz, permutation reps only."""
    import shutil
    os.makedirs(dst, exist_ok=True)
    idx = {}
    for l in open(os.path.join(src, "index.jsonl")):
        r = json.loads(l); T = r["T"]
        if rep(T) != T:
            continue
        if r.get("K"):
            shutil.copyfile(os.path.join(src, "f", f"{T}.lean.xz"), os.path.join(dst, f"circ_{T}.lean.xz"))
            idx[f"circ_{T}"] = {"K": r["K"], "bytes": r["bytes"]}
        else:
            idx[f"circ_{T}"] = {"none": str(r.get("why"))[:60]}
    with open(os.path.join(dst, "index.json.tmp"), "w") as f:
        json.dump(idx, f, sort_keys=True)
    os.replace(os.path.join(dst, "index.json.tmp"), os.path.join(dst, "index.json"))
    return len(idx)


if __name__ == "__main__" and sys.argv[1] == "--export":
    print(export(sys.argv[2], sys.argv[3])); sys.exit(0)

if __name__ == "__main__":
    OUT = sys.argv[1]; W = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    lo, hi = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, 65536)
    os.makedirs(os.path.join(OUT, "f"), exist_ok=True)
    ip = os.path.join(OUT, "index.jsonl")
    done = set()
    if os.path.exists(ip):
        done = {json.loads(l)["T"] for l in open(ip) if l.strip()}
    todo = [T for T in range(lo, hi) if T not in done and (os.environ.get("PRE4_ALL") or T == rep(T))]
    import random; random.Random(7).shuffle(todo)      # even progress over the table space
    with Pool(W, initializer=lambda: globals().__setitem__("OUT", OUT)) as pool, open(ip, "a") as f:
        for rec in pool.imap_unordered(one, todo, chunksize=16):
            f.write(json.dumps(rec) + "\n"); f.flush()
