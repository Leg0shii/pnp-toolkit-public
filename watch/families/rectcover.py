"""rectcover: rectangle-cover table rows ("Rectangles: the 0/1-entries of an n by m 0/1 matrix (rows in the sentence)
are covered by at most K all-0/1 rectangles", and the "takes more than K" side, i.e. its negation).

  upper  ∃ L ..., L.length ≤ K ∧ ...      -> SAT set cover over the maximal one-colour rectangles (pysat), written in
                                             the shape of the accepted L-meta-9315 (two kernel-decided tables)
  lower  ¬ (∃ L ..., L.length ≤ K ∧ ...)  -> research's hull search replayed by the kernel (team/rect/gen.py +
                                             template.lean; accepted L-meta-9982, PR 15146). Template:
                                             watch/families/_rectcover_lower.lean. The search is simulated here first:
                                             a file is written only if every branch dies within RECT_NODES nodes.
The statement must equal the canonical text rebuilt from its numbers, so odd variants are left alone.
False sides find nothing (no cover within K, or the search finds a cover): NOGEN. Known-false IDs (exact ILP,
team/rect-verdicts.txt) are skipped up front. Each step is tried once."""
import os, re, sys, json, time

NAME = "rectcover"
TRUSTED = True
BACKGROUND = True     # SAT / search simulation: watch.py runs generate() in watch/bggen.py, the round only submits
DESC = ("Rectangle-cover row: an explicit cover in the shape of the accepted L-meta-9315, or (lower side) an "
        "exhaustive hull search replayed by the kernel, in the shape of the accepted L-meta-9982.")
HERE = os.path.dirname(os.path.abspath(__file__))
MAXB = 524288
NODES = int(os.environ.get("RECT_NODES", "5000"))   # unsplit hull search: 3858 nodes compiled (L-meta-9992), 694k OOMs
LP_SECONDS = int(os.environ.get("RECT_LP_SECONDS", "300"))
LP_CELLS = int(os.environ.get("RECT_LP_CELLS", "450"))       # LP route only up to ~21x21: 31x31 took 500 s and was OOM-killed
LP_MEM = int(os.environ.get("RECT_LP_MEM_GB", "6"))
UPPER_WORK = int(os.environ.get("RECT_UPPER_WORK", "12000"))   # K*n*m of the cover table: 6174 took 161 s to compile
SAT_SECONDS = int(os.environ.get("RECT_SAT_SECONDS", "60"))
_TRIED = os.path.join(os.environ.get("WATCH_HOME", os.path.expanduser("~/pnp-desk/watch")), "rectcover_tried.json")
_VERDICTS = [os.environ.get("RECT_VERDICTS", ""), "/mnt/project-files/team/rect-verdicts.txt",
             os.path.join(HERE, "_rectcover", "verdicts.txt")]

R_ST = re.compile(r"^(¬ \()?∃ L : List \(Finset \(Fin (\d+)\) × Finset \(Fin (\d+)\)\), L\.length ≤ (\d+) ∧ "
                  r"\(∀ r ∈ L, ∀ i ∈ r\.1, ∀ j ∈ r\.2, \(\((\[[\d, ]*\]) : List ℕ\)\.getD i\.val 0\)\.testBit j\.val = "
                  r"(true|false)\)")


def canon(n, m, K, rows, col, neg):
    R = "(([" + ", ".join(map(str, rows)) + "] : List ℕ).getD i.val 0).testBit j.val = " + col
    s = (f"∃ L : List (Finset (Fin {n}) × Finset (Fin {m})), L.length ≤ {K} ∧ (∀ r ∈ L, ∀ i ∈ r.1, ∀ j ∈ r.2, {R}) ∧ "
         f"∀ (i : Fin {n}) (j : Fin {m}), {R} → ∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2")
    return f"¬ ({s})" if neg else s


def parse(g):
    st = (g.get("statement") or "").strip()
    mt = R_ST.match(st)
    if not mt:
        return None
    neg = bool(mt.group(1)); n, m, K = int(mt.group(2)), int(mt.group(3)), int(mt.group(4))
    rows = [int(x) for x in re.findall(r"\d+", mt.group(5))]
    col = mt.group(6)
    if not (1 <= n <= 32 and 1 <= m <= 32 and len(rows) == n and K <= 64):
        return None
    if canon(n, m, K, rows, col, neg) != st:
        return None
    return dict(neg=neg, n=n, m=m, K=K, rows=rows, col=col, st=st)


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


def false_ids():
    out = set()
    for p in _VERDICTS:
        try:
            for ln in open(p):
                w = ln.split()
                if len(w) >= 2 and w[0].startswith("L-") and w[1] == "FALSE":
                    out.add(w[0])
        except Exception:
            pass
    return out


def match(g):
    return parse(g) is not None and g["id"] not in _tried() and g["id"] not in false_ids()


# ---------------------------------------------------------------- matrix helpers
def colour(p):
    """rowc[i]: bit j set iff entry (i, j) has the stated colour; colc likewise by column."""
    n, m, c = p["n"], p["m"], p["col"] == "true"
    rowc = [(r if c else ~r) & ((1 << m) - 1) for r in p["rows"]]
    colc = [sum(((rowc[i] >> j) & 1) << i for i in range(n)) for j in range(m)]
    return rowc, colc


def maxrects(n, m, rowc):
    """All maximal one-colour rectangles as (row mask, column mask)."""
    allc, fr = set(), {(1 << m) - 1}
    while fr:
        new = set()
        for C in fr:
            for i in range(n):
                d = C & rowc[i]
                if d and d not in allc:
                    allc.add(d); new.add(d)
        fr = new
    R = set()
    for C in allc:
        rs = sum(1 << i for i in range(n) if rowc[i] & C == C)
        C2 = (1 << m) - 1
        for i in range(n):
            if rs >> i & 1:
                C2 &= rowc[i]
        R.add((rs, C2))
    return sorted(R)


# ---------------------------------------------------------------- upper side: explicit cover
PRESOLVED = os.environ.get("RECT_PRESOLVED", os.path.join(HERE, "_rectcover", "presolved"))


def _circ_set(n, rows):
    S = [j for j in range(n) if rows[0] >> j & 1]
    for i in range(n):
        if rows[i] != sum(1 << ((s + i) % n) for s in S):
            return None
    return S


def cached_cover(p):
    """w5's pre-solved family covers (team/presolved/rect, copied to _rectcover/presolved/<KEY>/{matrix,cover}.json):
    same matrix, or the same circulant up to a multiplier and a shift. Returns masks, checked here, or None."""
    import glob
    from math import gcd
    n, m, rows, col = p["n"], p["m"], p["rows"], 1 if p["col"] == "true" else 0
    rowc, _ = colour(p)
    for d in sorted(glob.glob(os.path.join(PRESOLVED, "*", "cover.json"))):
        try:
            mx = json.load(open(os.path.join(os.path.dirname(d), "matrix.json"))); cv = json.load(open(d))
        except Exception:
            continue
        if (mx.get("n"), mx.get("m"), mx.get("colour")) != (n, m, col) or cv.get("size", 99) > p["K"]:
            continue
        r2 = mx["rows"]; maps = []
        if r2 == rows:
            maps.append((list(range(n)), list(range(m))))
        elif n == m:
            S, S2 = _circ_set(n, rows), _circ_set(n, r2)
            if S is not None and S2 is not None:
                for t in range(1, n):
                    if gcd(t, n) == 1:
                        for sh in range(n):
                            if {(t * x + sh) % n for x in S2} == set(S):
                                maps.append(([(t * i) % n for i in range(n)], [(t * j + sh) % n for j in range(n)]))
        for rmap, cmap in maps:
            pick = [(sum(1 << rmap[i] for i in a), sum(1 << cmap[j] for j in b)) for a, b in cv["cover"]]
            if _ok(n, m, rowc, pick):
                return pick
    return None


def _ok(n, m, rowc, pick):
    for rs, C in pick:
        for i in range(n):
            if rs >> i & 1 and rowc[i] & C != C:
                return False
    return all(not (rowc[i] >> j & 1) or any(rs >> i & 1 and C >> j & 1 for rs, C in pick)
               for i in range(n) for j in range(m))


def find_cover(p):
    try:
        pick = cached_cover(p)
        if pick is not None:
            return pick
    except Exception as e:
        print("rectcover: cache lookup failed", repr(e)[:120], file=sys.stderr)
    return sat_cover(p)


def sat_cover(p):
    n, m, K = p["n"], p["m"], p["K"]
    rowc, _ = colour(p)
    E = [(i, j) for i in range(n) for j in range(m) if rowc[i] >> j & 1]
    if not E:
        return []
    R = maxrects(n, m, rowc) if n * m <= 450 else []      # 31x31: 1.5M maximal rectangles, minutes
    from pysat.solvers import Glucose4
    if R and len(R) <= 2000:                 # set cover over the maximal rectangles, at most K chosen
        from pysat.card import CardEnc, EncType
        cl = [[k + 1 for k, (rs, C) in enumerate(R) if rs >> i & 1 and C >> j & 1] for (i, j) in E]
        if K < len(R):
            cl += CardEnc.atmost(lits=list(range(1, len(R) + 1)), bound=K, top_id=len(R),
                                 encoding=EncType.seqcounter).clauses
        dec = lambda mo: [R[k] for k in range(len(R)) if mo[k] > 0]
    else:                              # direct: K rectangles given by row / column variables
        rv = lambda k, i: 1 + k * (n + m) + i
        cv = lambda k, j: 1 + k * (n + m) + n + j
        top = K * (n + m); cl = []
        for k in range(K):
            for i in range(n):
                for j in range(m):
                    if not rowc[i] >> j & 1:
                        cl.append([-rv(k, i), -cv(k, j)])
        for (i, j) in E:
            zs = []
            for k in range(K):
                top += 1; zs.append(top); cl += [[-top, rv(k, i)], [-top, cv(k, j)]]
            cl.append(zs)
        def dec(mo):
            S = set(x for x in mo if x > 0)
            out = []
            for k in range(K):
                rs = sum(1 << i for i in range(n) if rv(k, i) in S)
                C = sum(1 << j for j in range(m) if cv(k, j) in S)
                if rs and C:
                    out.append((rs, C))
            return out
    s = Glucose4(bootstrap_with=cl)
    t_end = time.time() + SAT_SECONDS; ok = None
    try:
        while ok is None and time.time() < t_end:
            s.conf_budget(20000)
            ok = s.solve_limited()
        model = s.get_model() if ok else None
    finally:
        s.delete()
    if not ok:
        return None
    pick = dec(model)
    # the cover must check here exactly as the kernel will check it
    assert len(pick) <= K
    for rs, C in pick:
        for i in range(n):
            if rs >> i & 1:
                assert rowc[i] & C == C
    for (i, j) in E:
        assert any(rs >> i & 1 and C >> j & 1 for rs, C in pick)
    return pick


def upper_file(p, mod, pick):
    n, m, K, st = p["n"], p["m"], p["K"], p["st"]
    ns = mod
    pick = pick + [(0, 0)] * (K - len(pick))           # empty rectangles pad the list to exactly K
    RM = "[" + ", ".join(str(rs) for rs, _ in pick) + "]"
    CM = "[" + ", ".join(str(C) for _, C in pick) + "]"
    rows = "[" + ", ".join(map(str, p["rows"])) + "]"
    col = p["col"]
    return f"""import Mathlib
import PEqualNP.Defs

namespace {ns}

-- Shape of the accepted L-meta-9315 (an explicit cover checked by two kernel-decided tables).

def A (i : Fin {n}) (j : Fin {m}) : Bool := (({rows} : List ℕ).getD i.val 0).testBit j.val

def RM : List ℕ := {RM}

def CM : List ℕ := {CM}

def RR (k : ℕ) : Finset (Fin {n}) := Finset.univ.filter (fun i => (RM.getD k 0).testBit i.val = true)

def CC (k : ℕ) : Finset (Fin {m}) := Finset.univ.filter (fun j => (CM.getD k 0).testBit j.val = true)

set_option maxRecDepth 100000 in
theorem hmono : ∀ k : Fin {K}, ∀ i : Fin {n}, ∀ j : Fin {m}, (RM.getD k.val 0).testBit i.val = true →
    (CM.getD k.val 0).testBit j.val = true → A i j = {col} := by decide +kernel

set_option maxRecDepth 100000 in
theorem hcov : ∀ i : Fin {n}, ∀ j : Fin {m}, A i j = {col} → ∃ k : Fin {K}, (RM.getD k.val 0).testBit i.val = true ∧
    (CM.getD k.val 0).testBit j.val = true := by decide +kernel

theorem main_aux : {st} := by
  refine ⟨(List.range {K}).map (fun k => (RR k, CC k)), by simp, ?_, ?_⟩
  · intro r hr i hi j hj
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
    simp only [RR, CC, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hmono ⟨k, List.mem_range.1 hk⟩ i j hi hj
  · intro i j h
    obtain ⟨k, h1, h2⟩ := hcov i j h
    refine ⟨(RR k.val, CC k.val), List.mem_map.2 ⟨k.val, List.mem_range.2 k.isLt, rfl⟩, ?_, ?_⟩
    · simp only [RR, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h1
    · simp only [CC, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h2

end {ns}

theorem {ns} : {st} :=
  {ns}.main_aux
"""


# ---------------------------------------------------------------- lower side: hull search (research's gen.py)
def order(n, m, rowc):
    E = [(i, j) for i in range(n) for j in range(m) if rowc[i] >> j & 1]
    ne = len(E); inc = [[False] * ne for _ in E]; deg = [0] * ne
    for a, (i, j) in enumerate(E):
        for b, (x, y) in enumerate(E):
            if a != b and not ((rowc[i] >> y & 1) and (rowc[x] >> j & 1)):
                inc[a][b] = True; deg[a] += 1
    used = [False] * ne; sat = [0] * ne; o = []
    for _ in range(ne):
        b = -1
        for e in range(ne):
            if not used[e] and (b < 0 or sat[e] > sat[b] or (sat[e] == sat[b] and deg[e] > deg[b])):
                b = e
        used[b] = True; o.append(E[b])
        for e in range(ne):
            if inc[b][e]:
                sat[e] += 1
    return o


class _Cap(Exception):
    pass


def simulate(K, rowc, colc, ordl, cap):
    """Python copy of the Lean `search` (same order, same short-circuits). Returns (value, nodes)."""
    cnt = [0]

    def search(k, hs):
        cnt[0] += 1
        if cnt[0] > cap:
            raise _Cap
        if k == len(ordl):
            return False
        i, j = ordl[k]
        if any(h1 >> i & 1 and h2 >> j & 1 for h1, h2 in hs):
            return search(k + 1, hs)
        for t, (h1, h2) in enumerate(hs):
            if (h2 & rowc[i]) == h2 and (h1 & colc[j]) == h1:
                if not search(k + 1, hs[:t] + [(h1 | 1 << i, h2 | 1 << j)] + hs[t + 1:]):
                    return False
        return K <= len(hs) or search(k + 1, [(1 << i, 1 << j)] + hs)

    sys.setrecursionlimit(max(10000, 4 * len(ordl) + 100))
    try:
        return search(0, []), cnt[0]
    except _Cap:
        return None, cnt[0]


def lower_file(p, mod, ordl, rowc, colc):
    n, m, K, rows = p["n"], p["m"], p["K"], p["rows"]
    c = p["col"] == "true"
    RC = sum(rowc[i] << (m * i) for i in range(n)); CC = sum(colc[j] << (n * j) for j in range(m))
    Edef = "(rows.getD i 0).testBit j" if c else "!((rows.getD i 0).testBit j)"
    T = open(os.path.join(HERE, "_rectcover", "lower.lean")).read()
    T = (T.replace("@NS@", mod).replace("@N@", str(n)).replace("@M@", str(m)).replace("@K@", str(K))
          .replace("@ROWS@", "[" + ", ".join(map(str, rows)) + "]").replace("@EDEF@", Edef)
          .replace("@RC@", str(RC)).replace("@CC@", str(CC))
          .replace("@ORD@", "[" + ", ".join("(%d, %d)" % e for e in ordl) + "]")
          .replace("@STMT@", p["st"]).replace("@COL@", p["col"])
          .replace("rw [h] <;> rfl", "rw [h]" if c else "rw [h]\n    rfl")
          .replace("@PF2@", "he" if c else "(Bool.not_eq_true' _).mp he"))
    assert "@" not in T.replace("@[", "")
    return T


def lp_route(g, mod, out):
    """w7's LP-weight lower bound (accepted L-meta-10046, L-meta-10052): only when the fractional cover LP
    exceeds K (genlp.py asserts otherwise). Split into 2^7 kernel-decided pieces (~7 GB peak)."""
    import subprocess, tempfile, resource
    p = parse(g)
    if p["n"] * p["m"] > LP_CELLS:
        print("rectcover:", g["id"], "LP route skipped (matrix too large)", file=sys.stderr)
        return False
    lim = lambda: resource.setrlimit(resource.RLIMIT_AS, (LP_MEM << 30, LP_MEM << 30))
    d = tempfile.mkdtemp(prefix="rectlp_")
    try:
        with open(os.path.join(d, "gaps.json"), "w") as f:
            json.dump({"gaps": [g]}, f)
        env = dict(os.environ, GAPS=os.path.join(d, "gaps.json"), OUT=d)
        t0 = time.time()
        try:
            r = subprocess.run([sys.executable, os.path.join(HERE, "_rectcover", "genlp.py"), g["id"], "1000", "7"],
                               capture_output=True, text=True, timeout=LP_SECONDS, env=env, preexec_fn=lim)
        except subprocess.TimeoutExpired:
            print("rectcover:", g["id"], "LP timeout", file=sys.stderr)
            return False
        f = os.path.join(d, mod.split(".")[-1] + ".lean")
        print("rectcover:", g["id"], "LP route", r.returncode, f"{time.time() - t0:.1f}s",
              (r.stderr.strip().splitlines() or [""])[-1][:160], file=sys.stderr)
        if r.returncode or not os.path.exists(f) or os.path.getsize(f) > MAXB:
            return False
        with open(f) as s, open(out, "w") as o:
            o.write(s.read())
        return out
    finally:
        import shutil
        shutil.rmtree(d, ignore_errors=True)


# ---------------------------------------------------------------- entry point
def generate(g, out):
    _mark(g["id"])
    p = parse(g)
    mod = g.get("module") or ("PEqualNP.Outside." + g["id"].replace("-", "_"))
    t0 = time.time()
    rowc, colc = colour(p)
    if p["neg"]:
        ordl = order(p["n"], p["m"], rowc)
        val, nodes = simulate(p["K"], rowc, colc, ordl, NODES)
        print("rectcover:", g["id"], "lower search", val, nodes, "nodes", f"{time.time() - t0:.1f}s", file=sys.stderr)
        if val is False:          # the search finds a cover: the row is false
            return False
        if val is True:
            txt = lower_file(p, mod, ordl, rowc, colc)
        else:
            return lp_route(g, mod, out)
    else:
        if p["K"] * p["n"] * p["m"] > UPPER_WORK:
            print("rectcover:", g["id"], "upper skipped (kernel table too large)", file=sys.stderr)
            return False
        pick = find_cover(p)
        print("rectcover:", g["id"], "upper cover", None if pick is None else len(pick), "of", p["K"],
              f"{time.time() - t0:.1f}s", file=sys.stderr)
        if pick is None:
            return False
        txt = upper_file(p, mod, pick)
    if len(txt.encode()) > MAXB:
        return False
    with open(out, "w") as f:
        f.write(txt)
    return out


if __name__ == "__main__":       # python3 rectcover.py gaps.json L-meta-N [out.lean]
    G = {x["id"]: x for x in json.load(open(sys.argv[1]))["gaps"]}
    _TRIED = "/dev/null/x"
    g = G[sys.argv[2]]
    print("parse", None if parse(g) is None else {k: v for k, v in parse(g).items() if k != "st"})
    print(generate(g, sys.argv[3] if len(sys.argv) > 3 else g["id"].replace("-", "_") + ".lean"))
