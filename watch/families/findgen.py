"""findgen: Research's FIND/witness generators (team/c15/find, copied to table/find; Lead d41) as one watcher family.
  crownauto.py : RepSizeAtMost (fun u v : Fin N => decide (u ≠ v)) B                (crown, explicit circuit)
  findmaj.py   : HasCircuitSize N (fun x => decide (K ≤ (List.ofFn x).count true)) B (threshold networks)
  findrep.py   : RepSizeAtMost (fun u v : Fin N => Nat.testBit T (N * u.val + v.val)) B (greedy OR-sharing cover)
  findadj.py   : HasCircuitSize 10 (adjFun (k := 5) (l := 5) (fun u v => Nat.testBit T (32*u.val+v.val))) B
Each: `<gen>.py gaps.json ID out.lean [secs]`, exit 0 = written, 3 = bound missed, 4 = other shape. findrep/findadj
are retried with 45 s after a miss at 8 s (Research's watch-find.sh). Negative sides (¬ / False) never match.
A step is tried once. Self-test: python3 watch/families/findgen.py gaps.json ID [out.lean]."""
import json, os, re, subprocess, sys, tempfile

NAME = "findgen"
TRUSTED = True
BACKGROUND = True        # findrep/findadj use a 4-process pool for up to ~1 min
DESC = "FIND/witness step (crown, threshold, OR-sharing cover, adjacency): an explicit circuit or representation, checked by decide in the file."
TK = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
FIND = os.path.join(TK, "table", "find")
sys.path.insert(0, FIND)
MAXB = 524288
_TRIED = os.path.join(os.environ.get("WATCH_HOME", os.path.expanduser("~/pnp-desk/watch")), "findgen_tried.json")
GENS = ("crownauto", "findmaj", "findrep", "findadj")


def _tried():
    try:
        return set(json.load(open(_TRIED)))
    except Exception:
        return set()


def _mark(gid):
    t = _tried(); t.add(gid)
    try:
        os.makedirs(os.path.dirname(_TRIED), exist_ok=True)
        with open(_TRIED + ".tmp", "w") as f:
            json.dump(sorted(t), f)
        os.replace(_TRIED + ".tmp", _TRIED)
    except Exception:
        pass


def which(g):
    st = (g.get("statement") or "").strip()
    if not st or st.startswith("¬") or (g.get("title") or "").startswith(("False", "It is false")):
        return None
    import importlib
    for name in GENS:
        try:
            if importlib.import_module(name).parse(st):
                return name
        except Exception:
            continue
    return None


QUICK = ("crownauto", "findmaj")     # answer in well under 1 s: run in match, so a missed bound is no match
_PRE = {}


def match(g):
    if g.get("id") in _tried():
        return False
    gen = which(g)
    if gen in QUICK:     # a below-best rung was a 0.0 s NOGEN in the background (PC GEN-BROKEN false alarm 09:38)
        o = os.path.join(tempfile.mkdtemp(prefix="findgen_pre_"), "out.lean")
        r = _run(g, gen, o, quiet=True)
        if r:
            _PRE[g["id"]] = r        # (a background generate re-runs it: quick)
        else:
            _mark(g["id"])           # tried once: a missed bound is final
        return bool(r)
    return gen is not None


def generate(g, out):
    if g.get("id") in _PRE:
        import shutil
        shutil.copyfile(_PRE.pop(g["id"]), out); _mark(g["id"]); return out
    _mark(g["id"])
    return _run(g, which(g), out)


def _run(g, gen, out, quiet=False):
    d = tempfile.mkdtemp(prefix="findgen_")
    gp = os.path.join(d, "gaps.json")
    with open(gp, "w") as f:
        json.dump({"gaps": [g]}, f)
    tries = [8, 45] if gen in ("findrep", "findadj") else [8]
    r = None
    for secs in tries:
        try:
            r = subprocess.run([sys.executable, os.path.join(FIND, gen + ".py"), gp, g["id"], out, str(secs)],
                               capture_output=True, text=True, timeout=secs * 4 + 120, cwd=FIND)
        except subprocess.TimeoutExpired:
            print("findgen: timeout", g["id"], gen, secs, file=sys.stderr); continue
        if r.returncode != 3:
            break
    if r is None or r.returncode or not os.path.exists(out):
        why = "bound missed" if r is not None and r.returncode == 3 else ((r.stderr or r.stdout).strip().splitlines() or ["failed"])[-1][:150] if r else "timeout"
        if not quiet:
            print("findgen: NOGEN", g["id"], gen, why, file=sys.stderr)
        return False
    if os.path.getsize(out) > MAXB:
        print("findgen: oversize", g["id"], os.path.getsize(out), file=sys.stderr)
        os.remove(out); return False
    return out


if __name__ == "__main__":
    import time
    gj = json.load(open(sys.argv[1])); gid = sys.argv[2]
    g = next(x for x in gj["gaps"] if x["id"] == gid)
    os.environ["WATCH_HOME"] = tempfile.mkdtemp(); _TRIED = os.path.join(os.environ["WATCH_HOME"], "t.json")
    out = sys.argv[3] if len(sys.argv) > 3 else os.path.join(tempfile.mkdtemp(), gid.replace("-", "_") + ".lean")
    t0 = time.time(); print("which", which(g), "match", match(g))
    print("generate", generate(g, out), round(time.time() - t0, 1), "s")
