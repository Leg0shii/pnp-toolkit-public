"""mask (Lead d50): ∃ C : Circuit, FanInTwo C ∧ C.size ≤ k ∧ Represents (fun u v : Fin N => (M : ℕ).testBit (c * u.val + v.val)) C
(the 4 by 4 bipartite-mask ladders, one-a-side promise). Lookup only, no search here: table/mask/lib.json (merged
witnesses harvested by table/mask/masklib.py, plus w9's full table when it lands in the same format) and circuits
learned here (WATCH_HOME/mask_lib.json); every row/column order, the transpose and the complement (+1 NOT) are tried
and the circuit is checked on all N*N promise inputs in Python before use. Rule (Lead d50): k >= the least stored
gate count fires the stored witness; k below it is no match (skipped). Proof layout: our merged L-meta-19175 file.
A step is tried once. Self-test: python3 watch/families/mask.py [STMT_FILE ID OUT.lean]."""
import json, os, subprocess, sys, time

NAME = "mask"
TRUSTED = True
BACKGROUND = True        # a library hit is fast() (fires inline at listing); a miss runs the CGP search in a fresh bg slot
DESC = "Bipartite-mask circuit: an explicit AND/OR/NOT circuit of fan-in two, checked on every one-a-side input by decide in the file."
TK = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(TK, "table", "mask"))
import masklib as mk  # noqa: E402

HOME = os.environ.get("WATCH_HOME", os.path.expanduser("~/pnp-desk/watch"))
_TRIED = os.path.join(HOME, "mask_tried.json")
LEARN = os.path.join(HOME, "mask_lib.json")
MAXB = 524288
_Q = {}
# Lead 13:45: on a library miss, search at the stated k: CGP (watch/families/_mask/cgp.c, Lead's team/lead/cgp),
# SEEDS seeds in parallel, SECS seconds each; compiled once per watcher home with gcc (no gcc = lookup only)
SEEDS = int(os.environ.get("MASK_SEEDS", "4"))
SECS = float(os.environ.get("MASK_SECS", "5"))
SEARCH = os.environ.get("MASK_SEARCH", "1") == "1"
CGP_SRC = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_mask", "cgp.c")
_BIN = [None]


def cgp_bin():
    """path of the compiled search binary, or None (gcc missing or failed: logged once)"""
    if _BIN[0] is not None:
        return _BIN[0] or None
    exe = os.path.join(HOME, "mask_cgp")
    try:
        if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(CGP_SRC):
            os.makedirs(HOME, exist_ok=True)
            r = subprocess.run(["gcc", "-O2", "-o", exe + ".tmp", CGP_SRC], capture_output=True, text=True, timeout=120)
            if r.returncode:
                raise RuntimeError(r.stderr.strip()[:200])
            os.replace(exe + ".tmp", exe)
        _BIN[0] = exe
    except Exception as e:
        print("mask: NO CGP SEARCH (gcc):", repr(e)[:200], file=sys.stderr)
        _BIN[0] = ""
    return _BIN[0] or None


def search(n, T, k, secs=None, seeds=None):
    """(gates, out) found by CGP at k gates, checked here, or None. Seeds run in parallel; the first hit wins."""
    exe = cgp_bin()
    if not exe or n * n > 64 or k < 1 or k > 40:
        return None
    M = sum(1 << (n * u + v) for u in range(n) for v in range(n) if T[u * n + v])
    ps = [subprocess.Popen([exe, str(n), str(M), str(k), str(secs or SECS), str(s + 1)], stdout=subprocess.PIPE,
                           stderr=subprocess.DEVNULL, text=True) for s in range(seeds or SEEDS)]
    best = None
    try:
        t0 = time.time()
        while ps and time.time() - t0 < (secs or SECS) + 5:
            for p in list(ps):
                if p.poll() is None:
                    continue
                ps.remove(p)
                try:
                    d = json.loads(p.stdout.read() or "{}")
                except Exception:
                    continue
                if d.get("gates"):
                    ops = ("and", "or", "not")
                    gates = [[ops[op], [a] if op == 2 else [a, b]] for op, a, b in d["gates"]]
                    if len(gates) <= k and mk.check(n, T, gates, d["out"]):
                        best = (gates, d["out"])
                        return best
            time.sleep(0.05)
    finally:
        for p in ps:
            p.kill()
    return best


def _learn(n, T, gates, out, src):
    L = mk.load(LEARN); key = mk.key(n, T)
    if key in L and len(L[key]["gates"]) <= len(gates):
        return
    L[key] = {"gates": gates, "out": out, "src": src + " cgp"}
    try:
        with open(LEARN + ".tmp", "w") as f:
            json.dump(L, f)
        os.replace(LEARN + ".tmp", LEARN)
    except OSError:
        pass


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


def _ver():
    v = []
    for f in (mk.LIB, LEARN):
        try:
            v.append(os.path.getmtime(f))
        except OSError:
            v.append(0)
    return tuple(v)


def _quick(g):
    """(parsed, gates, out, how) for the best stored circuit, or None"""
    k = (g.get("id"), g.get("statement"), _ver())
    if k in _Q:
        return _Q[k]
    r = None
    if not (g.get("title") or "").startswith(("False", "It is false")):
        p = mk.parse(g.get("statement") or "")
        if p:
            b = mk.lookup(p["n"], p["table"], [mk.load(), mk.load(LEARN)])
            if b:
                r = (p,) + b
    _Q[k] = r
    return r


def match(g):
    if g.get("id") in _tried():
        return False
    if fast(g):
        return True
    if not SEARCH or (g.get("title") or "").startswith(("False", "It is false")):
        return False
    p = mk.parse(g.get("statement") or "")
    return p is not None and p["n"] * p["n"] <= 64 and cgp_bin() is not None


def fast(g):
    try:
        q = _quick(g)
    except Exception:
        return False
    return q is not None and len(q[1]) <= q[0]["k"]


def generate(g, out):
    _mark(g["id"])
    q = _quick(g)
    if q is None or len(q[1]) > q[0]["k"]:
        p = mk.parse(g.get("statement") or "")
        if p is None or not SEARCH or (g.get("title") or "").startswith(("False", "It is false")):
            print("mask: NOGEN", g["id"], "no stored circuit within the bound", file=sys.stderr)
            return False
        t0 = time.time()
        f = search(p["n"], p["table"], p["k"])
        if f is None:
            print("mask: NOGEN", g["id"], "no stored circuit, CGP found none at k", p["k"],
                  f"({SEEDS} seeds x {SECS:.0f} s, {time.time() - t0:.1f} s)", file=sys.stderr)
            return False
        _learn(p["n"], p["table"], f[0], f[1], g["id"])
        q = (p, f[0], f[1], f"cgp {time.time() - t0:.1f}s")
    p, gates, o, how = q
    if not mk.check(p["n"], p["table"], gates, o):
        return False
    txt = mk.emit(g["id"], " ".join(g["statement"].split()), gates, o)
    if len(txt.encode()) > MAXB:
        return False
    with open(out, "w") as f:
        f.write(txt)
    print("mask:", g["id"], "bound", p["k"], "gates", len(gates), how, file=sys.stderr)
    return out


if __name__ == "__main__":
    os.environ.setdefault("WATCH_HOME", "/tmp/mask_selftest")
    if len(sys.argv) > 3:
        g = {"id": sys.argv[2], "statement": open(sys.argv[1]).read().strip(), "title": ""}
        print("match", match(g)); print("generate", generate(g, sys.argv[3])); sys.exit(0)
    import tempfile
    d = tempfile.mkdtemp(); _TRIED = os.path.join(d, "t.json"); LEARN = os.path.join(d, "l.json")
    S = ("∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ %d ∧ "
         "PEqualNP.Represents.Represents (fun u v : Fin 4 => (%d : ℕ).testBit (4 * u.val + v.val)) C")
    # merged L-meta-19175 circuit (mask 4683, 8 gates), learned file only: the exact table, a row/column
    # relabelling of it, its transpose and its complement must all be found and checked
    C = [["or", [1, 5]], ["or", [2, 6]], ["or", [1, 9]], ["or", [0, 4]], ["and", [8, 9]], ["not", [10]], ["and", [11, 13]], ["or", [12, 14]]]
    T = mk.table(4, 4683, 4); assert mk.check(4, T, C, 15)
    json.dump({mk.key(4, T): {"gates": C, "out": 15, "src": "L-meta-19175"}}, open(LEARN, "w"))
    def m_of(T2):
        return sum(b << i for i, b in enumerate(T2))
    perm = (2, 0, 3, 1); T_p = tuple(T[perm[u] * 4 + v] for u in range(4) for v in range(4))
    T_t = tuple(T[v * 4 + u] for u in range(4) for v in range(4)); T_c = tuple(1 - x for x in T)
    mk.LIB = os.path.join(d, "none.json")
    SEARCH = False            # lookup semantics first
    for nm, T2, k, want in (("exact", T, 8, True), ("below", T, 7, False), ("perm", T_p, 8, True),
                            ("transpose", T_t, 8, True), ("complement", T_c, 9, True), ("complement-tight", T_c, 8, False)):
        g = {"id": "L-meta-" + nm, "statement": S % (k, m_of(T2)), "title": ""}
        assert mk.parse(g["statement"])["table"] == T2
        assert match(g) == want, (nm, _quick(g))
        if want:
            o = os.path.join(d, nm + ".lean")
            assert generate(g, o) == o and '"' not in open(o).read() and (S % (k, m_of(T2))) in open(o).read()
    assert mk.parse("¬ " + S % (8, 4683)) is None
    # CGP search on a library miss (gcc present): the 19175 table at k = 8 with nothing stored must be found
    HOME = d; SEARCH = True; LEARN = os.path.join(d, "l2.json")
    if cgp_bin():
        import random
        rng = random.Random(7)
        S5 = S.replace("Fin 4", "Fin 5").replace("(4 * u.val", "(5 * u.val")
        for _ in range(200):     # a 5x5 table from a random 8-gate circuit that no stored circuit covers
            C2 = []
            for j in range(8):
                op = rng.choice(("and", "or", "or", "not")); a_ = rng.randrange(10 + j); b_ = rng.randrange(10 + j)
                C2.append([op, [a_] if op == "not" else [a_, b_]])
            T2 = tuple(mk.evalc(5, C2, 17, u, v) for u in range(5) for v in range(5))
            Mx = sum(b << i for i, b in enumerate(T2))
            g = {"id": "L-meta-search", "statement": S5 % (8, Mx), "title": ""}
            if 0 < Mx < (1 << 25) - 1 and len(set(T2)) > 1 and not fast(g):
                break
        assert match(g) and not fast(g)
        o = os.path.join(d, "search.lean"); t0 = time.time()
        assert generate(g, o) == o, "CGP did not find an 8-gate circuit"
        print("mask search ok in %.1f s (5x5 mask %d, k 8)" % (time.time() - t0, Mx))
        assert fast({"id": "L-meta-x", "statement": S5 % (8, Mx), "title": ""})     # learned for the next rung
    else:
        print("mask selftest: gcc missing, search skipped")
    print("mask selftest ok; lib", len(mk.load(os.path.join(TK, "table", "mask", "lib.json"))), "tables")
