"""value: atlas value steps (kind 'value'), table T on 4 inputs, statement '<size> 4 f @@VALUE@@ ∧ ∀ t, ...'.

  HasCircuitSize 4 (AND/OR/NOT)  -> table/vcirc.py (shapes of the accepted V_meta_9514__k5 and V_meta_9565__k1)
  HasLitSize 4, K = 6            -> table/vks/vks.py (k-sandhu compact shape, PR 14959; accepted V_meta_9718__k6)
  HasLitSize 4, 2 <= K <= 5      -> table/vgen.py (shape of the accepted V_meta_9726__k5)
  HasCircuitSize 4, K = 7        -> table/rund/gen7.py (live-state RunD checker of the accepted V_meta_9945__k9; < 1 s,
                                    ~127 KB; first compile L-meta-14054 OK in 21 s). Tables the cache marks
                                    'no circuit <= 6' go straight to gen7 when value_max >= 7.
Each step is tried once. Files over 524288 bytes are refused. generate() names its own file V_meta_N__kK.lean."""
import os, re, sys, json, subprocess
NAME = "value"
TRUSTED = True
BACKGROUND = True     # slow (SAT): watch.py runs generate() in watch/bggen.py, the round only submits
DESC = "Value step: SAT upper circuit plus a checkW-checked DRUP lower bound, in an accepted shape (credited in the file)."
TK = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
TBL = os.path.join(TK, "table")
sys.path.insert(0, TBL)
MAXB = 524288
_TRIED = os.path.join(os.environ.get("WATCH_HOME", os.path.expanduser("~/pnp-desk/watch")), "value_tried.json")
R_T = re.compile(r"^PEqualNP\.(MetaComplexity\.HasCircuitSize|Represents\.HasLitSize) 4 \(fun x : Fin 4 → Bool => "
                 r"\((\d+) : ℕ\)\.testBit \(PEqualNP\.MetaComplexity\.tableIndex x\)\) @@VALUE@@ ∧")


def _tried():
    try:
        return set(json.load(open(_TRIED)))
    except Exception:
        return set()


def _mark(gid):
    t = _tried(); t.add(gid)
    try:
        with open(_TRIED + ".tmp", "w") as f:
            json.dump(sorted(t), f)
        os.replace(_TRIED + ".tmp", _TRIED)
    except Exception:
        pass


def _parse(g):
    if g.get("kind") != "value":
        return None
    m = R_T.match((g.get("template") or "").strip())
    try:
        vmax = int(g.get("value_max") or 0)
    except ValueError:
        return None
    if not m or int(m.group(2)) >= 1 << 16:
        return None
    if not 1 <= vmax <= (7 if "Circuit" in m.group(1) else 6):
        return None
    return ("circ" if "Circuit" in m.group(1) else "lit"), int(m.group(2)), vmax


# Pre-solved tables: cache/v4circ (table/pre4.py) and cache/v4lit (w6, vgen/vks), one layout for both:
#   index.json {"<kind>_<T>": {"K": K, "bytes": B} | {"none": reason}}, files <kind>_<T>.lean.xz made for the placeholder
#   step L-meta-999999 (module V_meta_999999__kK). Only the 3,984 tables that are least under input permutation are
#   posted, and the cache covers them. A hit is a lookup (no SAT): the watcher runs it inline (fast()).
#   {"none": "k6-deferred"} or a missing entry = not pre-solved yet (normal generation).
CACHE = os.environ.get("VALUE_CACHE", os.path.join(TK, "cache"))
PH = "V_meta_999999__k"
_IDX = {}


def _index(kind):
    ip = os.path.join(CACHE, "v4" + kind, "index.json")
    try:
        mt = os.path.getmtime(ip)
    except OSError:
        return {}
    c = _IDX.get(kind)
    if not c or c[0] != mt:
        try:
            c = (mt, json.load(open(ip)))
        except Exception:
            return c[1] if c else {}
        _IDX[kind] = c
    return c[1]


def _entry(kind, T):
    e = _index(kind).get(f"{kind}_{T}")
    if not e or e.get("none") == "k6-deferred":
        return None
    return e


def fast(g):
    """True when the answer is a cache lookup: the watcher then runs generate() inline instead of in the background."""
    p = _parse(g)
    return bool(p) and _entry(p[0], p[1]) is not None


def _k7(kind, vmax, e):
    """True when the cache says 'no circuit <= 6' and the step allows 7: gen7 decides (it is fast)."""
    return kind == "circ" and vmax >= 7 and e is not None and not e.get("K") and "<= 6" in str(e.get("none", ""))


def _gen7(T, vmax, gid, d):
    sys.path.insert(0, os.path.join(TBL, "rund"))
    import gen7
    p, info = gen7.generate(T, min(vmax, 7), gid, d)
    if not p:
        return None
    if info[0] != 7 or info[2] > MAXB:      # only K = 7 is compile-tested in this shape
        os.remove(p)
        return None
    return p


def _cached(kind, T, vmax, gid, d):
    """(True, path or None) on a cache hit, (False, None) on a miss."""
    e = _entry(kind, T)
    if e is None:
        return False, None
    if _k7(kind, vmax, e):
        return True, _gen7(T, vmax, gid, d)
    K = e.get("K")
    if not K or K > vmax:
        return True, None
    import lzma
    try:
        txt = lzma.decompress(open(os.path.join(CACHE, "v4" + kind, f"{kind}_{T}.lean.xz"), "rb").read()).decode()
    except Exception:
        return False, None
    if len(txt.encode()) > MAXB:
        return True, None
    mod = _mod(gid, K)
    p = os.path.join(d, mod + ".lean")
    with open(p, "w") as f:
        f.write(txt.replace(PH + str(K), mod))
    return True, p


def match(g):
    return _parse(g) is not None and g["id"] not in _tried()


def _mod(gid, K):
    return f"V_{gid.replace('L-', '').replace('-', '_')}__k{K}"


def _lit(T, vmax, gid, d):
    import vgen
    K, gates = vgen.upper(T, vmax)
    if K is None or K < 2:
        return None
    p = os.path.join(d, _mod(gid, K) + ".lean")
    if K == 6:
        best = None
        import time as _t
        t_end = _t.time() + int(os.environ.get("VALUE_K6_SECONDS", "900"))   # the watcher round waits on this
        for sv in ("cd", "cd19", "g4", "lgl"):
            if _t.time() > t_end:
                break
            tmp = p + "." + sv
            try:
                r = subprocess.run([sys.executable, os.path.join(TBL, "vks", "vks.py"), str(T), gid, tmp, sv],
                                   capture_output=True, text=True, timeout=max(30, min(900, t_end - _t.time())))
            except subprocess.TimeoutExpired:
                continue
            if r.returncode == 0 and os.path.exists(tmp):
                b = os.path.getsize(tmp)
                if b <= MAXB and (best is None or b < best[0]):
                    if best: os.remove(best[1])
                    best = (b, tmp)
                else:
                    os.remove(tmp)
                if best and best[0] < 400000:
                    break
        if not best:
            return None
        os.replace(best[1], p)
        return p
    from pysat.solvers import Cadical153
    F = vgen.cnf(T, K - 1)
    s = Cadical153(bootstrap_with=F, with_proof=True)
    if s.solve():
        return None
    steps, m, clauses = vgen.drup_to_steps(F, s.get_proof())
    if not steps or steps[-1][1]:
        return None
    txt = vgen.emit(T, K, gates, steps, m, clauses, _mod(gid, K), F)
    if len(txt.encode()) > MAXB:
        return None
    with open(p, "w") as f:
        f.write(txt if txt.endswith("\n") else txt + "\n")
    return p


def generate(g, out):
    """Returns the written path (V_meta_N__kK.lean next to out) or False."""
    _mark(g["id"])
    kind, T, vmax = _parse(g)
    d = os.path.dirname(os.path.abspath(out))
    try:
        hit, p = _cached(kind, T, vmax, g["id"], d)
        if hit:
            return p or False
        if kind == "circ":
            import vcirc
            p, _ = vcirc.generate(T, min(vmax, 6), g["id"], d)
            if not p and vmax >= 7:
                p = _gen7(T, vmax, g["id"], d)
        else:
            p = _lit(T, vmax, g["id"], d)
    except Exception as e:
        print("value: generate failed", g["id"], repr(e)[:200], file=sys.stderr)
        return False
    return p or False
