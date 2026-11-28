"""graphprop (Lead d42): HasCircuitSize n (fun x : Fin n → Bool => F) B, F a formula in x i, !, &&, || (the maker's
graph-property ladders on 5-7 vertices: bipartite, independent set, matching, cover, colourable, ...; n up to 21).
Truth table by brute force; circuit from table/graphprop/lib.json (staged best circuits, keyed by the table, so the
maker's wording does not matter) plus circuits learned here (WATCH_HOME/graphprop_lib.json), else a structural build
of F, else no match (resynthesis runs offline in props.py stage; GP_SECS > 0 re-enables it here). Proof: packed truth-table file
(layout of the merged L-meta-18870 proof, credited in the file), see table/graphprop/gp.py.
fast(g) is True when a stored or structural circuit meets the bound (a lookup: the PR fires at listing).
A step is tried once. Self-test: python3 watch/families/graphprop.py [STMT_FILE ID OUT.lean]."""
import json, os, sys, time

NAME = "graphprop"
TRUSTED = True
BACKGROUND = False       # lookup + build only (PC thread 06:18): never resynthesizes in the watcher
DESC = "Graph-property circuit: an explicit AND/OR/NOT circuit checked against the brute-force truth table by decide in the file."
TK = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(TK, "table", "graphprop"))
import gp  # noqa: E402

HOME = os.environ.get("WATCH_HOME", os.path.expanduser("~/pnp-desk/watch"))
_TRIED = os.path.join(HOME, "graphprop_tried.json")
LEARN = os.path.join(HOME, "graphprop_lib.json")
SECS = float(os.environ.get("GP_SECS", "0"))     # resynthesis is offline (props.py stage); 0 = never here
MAXB = 524288
_FAST = {}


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


def _learned():
    try:
        return json.load(open(LEARN))
    except Exception:
        return {}


def _learn(n, T, g, o, name):
    L = _learned(); k = gp.tabkey(n, T)
    if k in L and len(L[k]["gates"]) <= len(g):
        return
    L[k] = {"name": name, "gates": g, "out": o, "t": time.strftime("%Y-%m-%dT%H:%MZ", time.gmtime())}
    try:
        with open(LEARN + ".tmp", "w") as f:
            json.dump(L, f)
        os.replace(LEARN + ".tmp", LEARN)
    except Exception:
        pass


def _stored(n, T):
    """best (gates, out, how) from lib.json and the learned file, complement allowed (+1 NOT)"""
    best = gp.lookup(n, T)
    best = (best[0], best[1], "lib " + best[2]) if best else None
    x = gp.lookup_in(_learned(), n, T)
    if x and (best is None or len(x[0]) < len(best[0])):
        best = (x[0], x[1], "learned " + x[2])
    return best


def _libver():
    v = []
    for f in (gp.LIB, LEARN):
        try:
            v.append(os.path.getmtime(f))
        except OSError:
            v.append(0)
    return tuple(v)


def _quick(g):
    """(parsed, table, gates, out, how) with the best circuit found without search, or None for another shape"""
    gid = (g.get("id"), _libver())
    if gid in _FAST:
        return _FAST[gid]
    st = g.get("statement") or ""
    if (g.get("title") or "").startswith(("False", "It is false")):
        return None
    p = gp.parse(st)
    if p is not None and len(st) > 60000:
        p = None          # very long formulas: the structural build alone takes seconds
    if p is None:
        _FAST[gid] = None; return None
    n = p["n"]; T = gp.ftable(n, p["ast"]); cands = []
    s = _stored(n, T)
    if s:
        cands.append(s)
    for gg, o in gp.builds(n, p["ast"]):
        gg, o = gp._prune(n, gg, o); cands.append((gg, o, "build"))
    cands = [c for c in cands if gp.ctable(n, c[0], c[1]) == T]
    cands.sort(key=lambda c: len(c[0]))
    r = (p, T) + cands[0]
    _FAST[gid] = r
    return r


def claims(g):
    """circtable defers to this family for n >= 10 and bounds above 12 (its SAT search cannot reach those)"""
    p = gp.parse(g.get("statement") or "")
    return p is not None and p["n"] >= 10 and p["B"] > 12


def match(g):
    """only steps a stored or structural circuit already meets: no search, no background slot"""
    if g.get("id") in _tried():
        return False
    try:
        q = _quick(g)
    except Exception:
        return False
    return q is not None and len(q[2]) <= q[0]["B"]


def fast(g):
    try:
        q = _quick(g)
    except Exception:
        return False
    return q is not None and len(q[2]) <= q[0]["B"]


def generate(g, out):
    _mark(g["id"])
    q = _quick(g)
    if q is None:
        return False
    p, T, gates, o, how = q
    n, B = p["n"], p["B"]
    if len(gates) > B and SECS > 0:
        g2, o2 = gp.resyn(n, gates, o, B, SECS, 3)
        g2, o2 = gp._prune(n, g2, o2)
        if gp.ctable(n, g2, o2) == T and len(g2) < len(gates):
            gates, o, how = g2, o2, "resyn"
            _learn(n, T, gates, o, g["id"])
    if len(gates) > B:
        print("graphprop: NOGEN", g["id"], "bound", B, "best", len(gates), how, file=sys.stderr)
        return False
    txt = gp.emit(g["id"], g["statement"], p, gates, o)
    if len(txt.encode()) > MAXB:
        print("graphprop: oversize", g["id"], file=sys.stderr)
        return False
    with open(out, "w") as f:
        f.write(txt)
    print("graphprop:", g["id"], "n", n, "bound", B, "gates", len(gates), how, file=sys.stderr)
    return out


if __name__ == "__main__":
    os.environ.setdefault("WATCH_HOME", "/tmp/graphprop_selftest")
    if len(sys.argv) > 3:
        g = {"id": sys.argv[2], "statement": open(sys.argv[1]).read().strip(), "title": ""}
        print("match", match(g), "fast", fast(g))
        print("generate", generate(g, sys.argv[3]))
        sys.exit(0)
    # built-in: independent set of size 3 on 5 vertices (10 edge inputs), loose bound -> structural build is enough
    import itertools
    E = list(itertools.combinations(range(5), 2)); idx = {e: i for i, e in enumerate(E)}
    terms = []
    for a, b, c in itertools.combinations(range(5), 3):
        terms.append("(" + " && ".join("!(x %d)" % idx[e] for e in ((a, b), (a, c), (b, c))) + ")")
    st = "PEqualNP.MetaComplexity.HasCircuitSize 10 (fun x : Fin 10 → Bool => %s) 40" % " || ".join(terms)
    g = {"id": "L-meta-0", "statement": st, "title": ""}
    os.makedirs("/tmp/graphprop_selftest", exist_ok=True)
    _TRIED = "/tmp/graphprop_selftest/graphprop_tried.json"; LEARN = "/tmp/graphprop_selftest/graphprop_lib.json"
    assert gp.parse(st) is not None and claims(g)
    assert gp.parse("¬ " + st) is None
    assert match(g) and fast(g), _quick(g)[2:]
    o = "/tmp/graphprop_selftest_out.lean"
    assert generate(g, o) == o and "HasCircuitSize 10 target 40" in open(o).read() and '"' not in open(o).read()
    print("graphprop selftest ok", len(_quick(g)[2]), "gates")
