"""nglookup: one-NOT 7-vertex positives ("At fan-in two, one NOT gate saves nothing on edges ...") whose graph is
pre-solved in cache/notgate/ (w8's table/notgate_pre/gen.py, 10856 live-wire shape). Lookup by canonical edge form
(gen.canon over all 7! relabelings), relabel to the posted vertex order, emit: under a second, no search, so the
watcher runs it inline (fast). Sorted before notgate.py: a cache miss falls through to the notgate family.
8-vertex positives ("Fin 8", waves from L-meta-14074): looked up in cache/notgate8/ (w9's pre-solves with team
gen8.py, copied to table/notgate8/) by gen8's canonical key over all 8! relabelings, emitted by gen8 in a
subprocess (its search module differs from the 7-vertex one): about a second."""
import os, sys, json, gzip, importlib, itertools, subprocess, tempfile

NAME = "nglookup"
TRUSTED = True
DESC = ("One-NOT step: the signed live-wire search and checker of the merged L-meta-10856 (same repository, "
        "Apache-2.0) with search tables pre-computed for this graph (credited in the file).")
TK = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
NGP = os.path.join(TK, "table", "notgate_pre")
TITLE = "At fan-in two, one NOT gate saves nothing on edges"
MAXB = 524288
G8 = os.path.join(TK, "table", "notgate8", "gen8.py")
PRE8 = os.environ.get("NOTGATE8_PRE", os.path.join(TK, "cache", "notgate8"))
_G = []


def _gen():
    if not _G:
        if NGP not in sys.path:
            sys.path.insert(0, NGP)
        for m in ("search", "gen"):            # w8's modules; never a same-named module from elsewhere
            if m in sys.modules and not str(getattr(sys.modules[m], "__file__", "")).startswith(NGP):
                del sys.modules[m]
        _G.append(importlib.import_module("gen"))
    return _G[0]


_KEY = {}      # statement -> canonical key (canon tries 5040 relabelings: compute once per step)


def _canon8(E):
    """= gen8.canon (team/notgate/gen8.py, NV=8): least sorted edge tuple over all 8! relabelings."""
    best = None
    for p in itertools.permutations(range(8)):
        k = tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in E))
        if best is None or k < best:
            best = k
    return "_".join(f"{a}-{b}" for a, b in best)


def _edges8(st):
    import re
    m = re.search(r"\(\[([0-9, ]+)\] : List ℕ\)", st)
    xs = [int(t) for t in m.group(1).split(",")]
    if len(xs) % 2 or any(not 0 <= v < 8 for v in xs):
        raise ValueError("not an 8-vertex edge list")
    return [(xs[i], xs[i + 1]) for i in range(0, len(xs), 2)]


def _sol_path8(g, st):
    if st not in _KEY:
        try:
            _KEY[st] = _canon8(_edges8(st))
        except Exception:
            _KEY[st] = None
    key = _KEY[st]
    p = os.path.join(PRE8, f"{key}.json.gz") if key else None
    if not p or not os.path.exists(p):
        return None
    try:
        if "fail" in json.loads(gzip.open(p).read()):
            return None
    except Exception:
        return None
    return p


def _sol_path(g):
    st = g.get("statement") or ""
    if not (g.get("title") or "").startswith(TITLE) or "GateOp.not" not in st:
        return None
    if "Fin 8 → Bool" in st and not st.lstrip().startswith("¬"):
        return _sol_path8(g, st)
    if "Fin 7 → Bool" not in st or "Fin 8 → Bool" in st:     # 8-vertex graphs: no cache, not ours (NOGEN)
        return None
    gen = _gen()
    if st not in _KEY:
        try:
            _KEY[st] = gen.canon(gen.edges_of(st))[0]
        except Exception:
            _KEY[st] = None
    key = _KEY[st]
    if key is None:
        return None
    p = os.path.join(gen.PRE, key + ".json.gz")
    if not os.path.exists(p):
        return None
    try:
        if "fail" in json.loads(gzip.open(p).read()):
            return None
    except Exception:
        return None
    return p


def match(g):
    return _sol_path(g) is not None


def fast(g):
    return True


def _gen8(g, out):
    d = tempfile.mkdtemp(prefix="ng8_")
    gp = os.path.join(d, "gaps.json")
    with open(gp, "w") as f:
        json.dump({"gaps": [g]}, f)
    try:
        r = subprocess.run([sys.executable, G8, g["id"], out], cwd=d, capture_output=True, text=True, timeout=300,
                           env=dict(os.environ, GAPS=gp, PRESOLVED=PRE8, NV="8"))
    except subprocess.TimeoutExpired:
        print("nglookup: gen8 timeout", g["id"], file=sys.stderr)
        return False
    if r.returncode or not os.path.exists(out):
        print("nglookup: gen8", g["id"], (r.stderr or r.stdout).strip()[-200:], file=sys.stderr)
        return False
    return os.path.getsize(out) <= MAXB


def generate(g, out):
    if "Fin 8 → Bool" in (g.get("statement") or ""):
        return _gen8(g, out)
    gen = _gen()
    try:
        gen.emit(g["id"], g["statement"], out)
    except Exception as e:
        print("nglookup:", g["id"], repr(e)[:200], file=sys.stderr)
        return False
    return os.path.exists(out) and os.path.getsize(out) <= MAXB
