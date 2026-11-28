"""mainmatch: a posted step whose statement is ALREADY proved on main (as the last theorem of some
lean/PEqualNP/Outside/L_*.lean) is answered with that accepted file, renamed to the posted module.

Happens with reduction children: authors cut a step into hypotheses, and some hypotheses are verbatim
copies of lemmas that are already checked (w12 found 28 of 302 open-PR hypotheses on 2026-11-25).
match() is strict so it never shadows preproof: same numeral set and same capitalised constants as an
indexed main statement AND either the same normalised text or a Lean `rfl` check (cached per step).
generate() keeps the accepted proof, puts the posted statement and module into the final theorem, and
renames the source module's namespaces (rule 7). No compile (submit-first); CI judges the file."""
import os, re, json, subprocess, tempfile, shutil, time

NAME = "mainmatch"
TRUSTED = True
DESC = "The posted statement is already proved on main; that accepted file is reused, renamed and credited."
TK = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
LEAN_DIR = os.environ.get("PNP_LEAN_DIR", "/home/pnp/pequalnp-proofs/lean")
OUT = os.path.join(LEAN_DIR, "PEqualNP", "Outside")
CAP = int(os.environ.get("MAINMATCH_CAP", "300"))
LIMIT = 524288 - 4096
_idx = {"t": 0, "files": {}}           # fn -> (mtime, rec or None)
_eq = {}                               # (gid, fn) -> bool
_BUDGET = [0.0, 0.0]                   # [window start, seconds of Lean rfl checks spent in it]
_NUM = re.compile(r"\b\d+\b")
_CONST = re.compile(r"\b[A-Z][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
_HEAD = re.compile(r"^theorem (PEqualNP\.Outside\.[A-Za-z0-9_]+)\s*:", re.M)


def _norm(s):
    s = " ".join((s or "").split())
    s = re.sub(r"\((\d+) : ℕ\)", r"\1", s)
    s = re.sub(r"\((\d+) : Fin \(?\d+\)?\)", r"\1", s)
    s = re.sub(r"PEqualNP\.(MetaComplexity|CircuitLowerBounds|NotBracket)\.", "", s)
    return s


def _shape(s):
    """normalised text with short lower-case names (binders: x, y, x1, e, hk) blanked: alpha-variants agree."""
    return re.sub(r"\b[a-z][a-z0-9_']{0,2}\b", "_", _norm(s)).replace("(", "").replace(")", "")


def _fp(s):
    s = _norm(s)
    return (frozenset(int(x) for x in _NUM.findall(s)),
            frozenset(t.split(".")[-1] for t in _CONST.findall(s)))


def _parse(fn):
    try:
        if os.path.getsize(fn) > LIMIT:
            return None
        txt = open(fn, encoding="utf-8").read()
    except OSError:
        return None
    heads = list(_HEAD.finditer(txt))
    if not heads:
        return None
    h = heads[-1]
    mod = "PEqualNP.Outside." + os.path.basename(fn)[:-5]
    if h.group(1) != mod:
        return None
    k = txt.find(":= by", h.end())       # statements may hold `let x := ..`: prefer the tactic block
    if k < 0:
        k = txt.find(":=", h.end())
    if k < 0:
        return None
    st = txt[h.end():k]
    return {"mod": mod, "stmt": st, "norm": _norm(st), "shape": _shape(st), "fp": _fp(st), "head": h.start(), "body": k}


def _refresh():
    if time.time() - _idx["t"] < 600:
        return
    _idx["t"] = time.time()
    try:
        names = [n for n in os.listdir(OUT) if n.startswith("L_") and n.endswith(".lean")
                 and not re.match(r"L_meta_9999\d\.lean$", n)]      # stand-in names of local checks
    except OSError:
        return
    files = {}
    for n in names:
        fn = os.path.join(OUT, n)
        try:
            mt = os.path.getmtime(fn)
        except OSError:
            continue
        old = _idx["files"].get(fn)
        files[fn] = old if old and old[0] == mt else (mt, _parse(fn))
    _idx["files"] = files


def _cands(g):
    _refresh()
    st = g.get("statement") or ""
    if not st or g.get("kind") == "value":
        return []
    fp = _fp(st)
    own = os.path.join(OUT, os.path.basename(g.get("file") or "x"))
    return [fn for fn, (_, r) in _idx["files"].items() if r and r["fp"] == fp and fn != own]


def _rfl(g, fn):
    key = (g["id"], fn)
    if key in _eq:
        return _eq[key]
    r = _idx["files"][fn][1]
    txt = open(fn, encoding="utf-8").read()
    imps = [l for l in txt.split("\n") if l.startswith("import ")]
    for m in ["Mathlib"] + list(g.get("imports") or []):
        if "import " + m not in imps:
            imps.append("import " + m)
    opens = " ".join(l[5:].strip() for l in txt[:r["head"]].split("\n")
                     if l.startswith("open ") and not l.rstrip().endswith(" in") and "PEqualNP.Outside" not in l)
    src = "\n".join(imps) + "\n\n" + (f"open {opens} in\n" if opens else "") + \
        f"example :\n    ({g['statement']}) =\n  ({r['stmt'].strip()}) := rfl\n"
    d = tempfile.mkdtemp(prefix="mm-")
    ok = False
    try:
        p = os.path.join(d, "E.lean")
        open(p, "w").write(src)
        cmd = ["lake", "env", "lean", p]
        lc = os.path.join(TK, "lcap.sh")
        if os.path.exists(lc):
            cmd = [lc, "6", "nice", "-n", "5"] + cmd
        out = subprocess.run(cmd, cwd=LEAN_DIR, capture_output=True, text=True, timeout=CAP)
        ok = out.returncode == 0 and "error" not in (out.stdout + out.stderr)
    except Exception:
        ok = False
    finally:
        shutil.rmtree(d, ignore_errors=True)
    _eq[key] = ok
    return ok


def _pick(g):
    cs = _cands(g)
    n = _norm(g.get("statement"))
    same = [fn for fn in cs if _idx["files"][fn][1]["norm"] == n]
    if same:
        return same[0]
    # Lean rfl only for alpha-variants (same shape), at most 2 per step, and within a time budget so a batch of
    # look-alike steps (e.g. "It is false that" twins of proved steps) can never stall the watcher's rounds
    sh = _shape(g.get("statement"))
    for fn in [fn for fn in cs if _idx["files"][fn][1]["shape"] == sh][:2]:
        if (g["id"], fn) not in _eq:
            if time.time() - _BUDGET[0] > 60:
                _BUDGET[:] = [time.time(), 0.0]
            if _BUDGET[1] > 20:
                return None
            t0 = time.time()
            ok = _rfl(g, fn)
            _BUDGET[1] += time.time() - t0
        else:
            ok = _eq[(g["id"], fn)]
        if ok:
            return fn
    return None


def match(g):
    return _pick(g) is not None


def build(g, fn):
    r = _idx["files"][fn][1]
    txt = open(fn, encoding="utf-8").read()
    new = txt[:r["head"]] + f"theorem {g['module']} :\n    {g['statement']} " + txt[r["body"]:]
    new = re.sub(re.escape(r["mod"]) + r"(?![0-9A-Za-z])", g["module"], new)
    lines = new.split("\n")
    imps = [l for l in lines if l.startswith("import ")]
    for m in g.get("imports") or []:
        if "import " + m not in imps:
            imps.append("import " + m)
    rest = [l for l in lines if not l.startswith("import ")]
    credit = f"-- Proof copied from the accepted upstream file {os.path.basename(fn)} (Apache-2.0; credit to its authors)."
    return "\n".join(imps + [credit] + rest)


def generate(g, out):
    fn = _pick(g)
    if not fn:
        return False
    res = build(g, fn)
    if len(res.encode()) > 524288:
        return False
    with open(out, "w") as f:
        f.write(res if res.endswith("\n") else res + "\n")
    return True
