"""preproof: fire a proof the moment its step is posted.

AI workers prove the hypotheses of OPEN reduction PRs ahead of time (pre/scrape.py lists them,
worker/claim.py pre locks one, worker/preready.sh pushes branch preproof/<key> holding
preproof/<key>.lean). Each file ends with ONE theorem `theorem PEqualNP.Outside.Pre ... := by`.

When a step is posted, match() looks for pre-proofs whose statement fingerprint (numerals and
identifier names) fits the posted statement; generate() puts the POSTED statement and module name
into the final theorem's header, keeps the proof, and compiles it locally with an axiom check.
Only a file that compiles with no sorry and only the three standard axioms is handed on (then the
watcher's formatscan + race check + PR). The official checker is skipped for speed: the win goes to
whoever is first, and CI judges the file anyway."""
import os, re, subprocess, time, tempfile, shutil, concurrent.futures as cf

NAME = "preproof"
TRUSTED = True
DESC = "Proof prepared ahead of posting from the open reduction that posted this step; submitted at once, CI judges it."
TK = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
LEAN_DIR = os.environ.get("PNP_LEAN_DIR", "/home/pnp/pequalnp-proofs/lean")
CAP = int(os.environ.get("PRE_COMPILE_CAP", "600"))
_cache = {"t": 0, "files": {}}       # key -> (sha, text)
_TOKEN = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
_STOP = {"fun", "let", "have", "if", "then", "else", "by", "Fin", "Bool", "List", "Nat", "true", "false",
         "Prop", "Type", "Finset", "decide", "Decidable", "ofFn", "getD", "card", "length", "and", "or", "not"}


def _refresh():
    if time.time() - _cache["t"] < 30:
        return
    _cache["t"] = time.time()
    out = subprocess.run(["git", "-C", TK, "ls-remote", "origin", "refs/heads/preproof/*"],
                         capture_output=True, text=True, timeout=120).stdout
    live = {}
    for line in out.splitlines():
        sha, ref = line.split()
        key = ref.split("refs/heads/preproof/")[1]
        if key in _cache["files"] and _cache["files"][key][0] == sha:
            live[key] = _cache["files"][key]; continue
        subprocess.run(["git", "-C", TK, "fetch", "-q", "origin", sha], capture_output=True, timeout=300)
        txt = subprocess.run(["git", "-C", TK, "show", f"{sha}:preproof/{key}.lean"], capture_output=True, text=True).stdout
        if txt:
            live[key] = (sha, txt)
    _cache["files"] = live


def _fp(s):
    nums = {int(x) for x in re.findall(r"\b\d+\b", s) if int(x) > 2}
    names = {t.split(".")[-1] for t in _TOKEN.findall(s) if len(t) > 3 and t not in _STOP and not re.fullmatch(r"x\d+", t)}
    return nums, names


def _stmt_of(txt):
    m = list(re.finditer(r"^theorem\s+\S+\s*:", txt, re.M))
    if not m:
        return None, None
    head = m[-1]
    k = txt.find(":= by", head.end())
    return (txt[head.end():k], head) if k > 0 else (None, None)


_FP = {}      # sha -> fingerprint of that pre-proof's statement (None: no statement); computed once per file


def _pre_fp(key):
    sha, txt = _cache["files"][key]
    if sha not in _FP:
        st, _ = _stmt_of(txt)
        _FP[sha] = _fp(st) if st else None
    return _FP[sha]


def _score_fp(pfp, sfp):
    if not sfp:
        return 0
    (pn, pw), (sn, sw) = pfp, sfp
    if pn != sn:
        return 0
    if not sw:
        return 0.5
    return len(pw & sw) / max(1, len(pw | sw))


def _score(posted, txt):
    st, _ = _stmt_of(txt)
    return _score_fp(_fp(posted), _fp(st)) if st else 0


def _cands(g):
    """Cheap prefilter only (same set of numerals); _equal() is the real test. The posted statement is fingerprinted
    once and each pre-proof once per file (was: every pre-proof re-parsed for every step, ~150 ms a step)."""
    _refresh()
    pfp = _fp(g.get("statement") or "")
    sc = sorted(((_score_fp(pfp, _pre_fp(k)), k) for k in _cache["files"]), reverse=True)
    return [k for s, k in sc if s > 0][:40]


def version():
    """Changes whenever the set of pre-proofs changes, so the watcher retries steps that had no match."""
    _refresh()
    return ",".join(sorted(f"{k}:{v[0][:8]}" for k, v in _cache["files"].items()))


def match(g):
    if not g.get("statement"):        # value steps (kind 'value') carry a template, no statement: not ours
        return False
    return bool(_cands(g))


def _equal(g, keys):
    """Keys whose statement is definitionally the posted statement: one Lean file, one
    `example : (posted) = (pre statement) := rfl` per candidate, under that pre-proof's own `open` lines."""
    imps = ["Mathlib"] + [m for m in g["imports"] if m != "Mathlib"]
    parts, spans = ["\n".join("import " + m for m in imps), ""], []
    line = len(parts[0].split("\n")) + 2
    for k in keys:
        txt = _cache["files"][k][1]
        st, _ = _stmt_of(txt)
        opens = " ".join(l[5:].strip() for l in txt.split("\n") if l.startswith("open ") and not l.rstrip().endswith(" in"))
        block = (f"open {opens} in\n" if opens else "") + "set_option maxHeartbeats 200000 in\n" + \
                f"example :\n    ({g['statement']}) =\n  ({st.strip()}) := rfl\n"
        n = block.count("\n")
        spans.append((k, line, line + n))
        parts.append(block)
        line += n + 1
    d = tempfile.mkdtemp(prefix="pre-eq-")
    try:
        p = os.path.join(d, "E.lean")
        with open(p, "w") as f:
            f.write("\n".join(parts))
        r = subprocess.run([os.path.join(TK, "lcap.sh"), os.environ.get("PRE_LCAP", "6"), "nice", "-n", "5",
                            "lake", "env", "lean", p], cwd=LEAN_DIR, capture_output=True, text=True, timeout=CAP)
        bad = {int(m) for m in re.findall(r"E\.lean:(\d+):\d+: error", r.stdout + r.stderr)}
        if r.returncode and not bad:     # crash, lcap kill, import failure: no candidate is known to match
            return []
        return [k for k, a, b in spans if not any(a <= x <= b for x in bad)]
    except subprocess.TimeoutExpired:
        return []
    finally:
        shutil.rmtree(d, ignore_errors=True)


def _swap(g, key):
    """The pre-proof with the posted statement and module put in (no compile)."""
    txt = _cache["files"][key][1]
    st, head = _stmt_of(txt)
    body = txt[txt.find(":= by", head.end()):]
    pre = txt[:head.start()]
    for m in g["imports"]:
        if not re.search(rf"^import {re.escape(m)}\s*$", pre, re.M):
            pre = f"import {m}\n" + pre
    lines = pre.split("\n")
    pre = "\n".join([l for l in lines if l.startswith("import ")] + [l for l in lines if not l.startswith("import ")])
    new = f"{pre}theorem {g['module']} :\n    {g['statement']} {body}"
    nk = re.escape("PEqualNP.Outside.Pre_" + key.replace("-", "_"))
    return re.sub(nk + r"(?![0-9A-Za-z])", g["module"], new)


def _build(g, key):
    txt = _cache["files"][key][1]
    st, head = _stmt_of(txt)
    body = txt[txt.find(":= by", head.end()):]
    pre = txt[:head.start()]
    # the step's own imports must be present; Mathlib may stay
    for m in g["imports"]:
        if not re.search(rf"^import {re.escape(m)}\s*$", pre, re.M):
            pre = f"import {m}\n" + pre
    lines = pre.split("\n")
    imps = [l for l in lines if l.startswith("import ")]
    rest = [l for l in lines if not l.startswith("import ")]
    pre = "\n".join(imps + rest)
    new = f"{pre}theorem {g['module']} :\n    {g['statement']} {body}"
    # CONTRIBUTING rule 7: helpers live in a namespace named after the module. Pre-proofs keep them in
    # PEqualNP.Outside.Pre_<key> (or a name below it); rename that to the posted module everywhere.
    nk = re.escape("PEqualNP.Outside.Pre_" + key.replace("-", "_"))
    new = re.sub(nk + r"(?![0-9A-Za-z])", g["module"], new)
    d = tempfile.mkdtemp(prefix="pre-")
    try:
        p = os.path.join(d, "T.lean")
        with open(p, "w") as f:
            f.write(new + f"\n\n#print axioms {g['module']}\n")
        # PC rule: every lean process under the anon-RSS watchdog and nice; candidates one at a time (generate)
        big = len(new) > 300000      # certificate-sized files (7567 children: ~400 s elaboration, ~7 GB anon)
        r = subprocess.run([os.path.join(TK, "lcap.sh"), os.environ.get("PRE_LCAP", "8" if big else "6"), "nice", "-n", "5",
                            "lake", "env", "lean", p], cwd=LEAN_DIR, capture_output=True, text=True,
                           timeout=max(CAP, 1100) if big else CAP)
        out = r.stdout + r.stderr
        ax = re.findall(r"depends on axioms: \[([^\]]*)\]", out)
        axok = "does not depend on any axioms" in out or (
            ax and set(a.strip() for a in ax[-1].split(",")) <= {"propext", "Classical.choice", "Quot.sound"})
        ok = r.returncode == 0 and "error" not in out and "sorry" not in out and bool(axok)
        return new if ok else None
    except subprocess.TimeoutExpired:
        return None
    finally:
        shutil.rmtree(d, ignore_errors=True)


def _norm(s):
    return " ".join((s or "").split())


def _strip(s):
    t = _norm(s)
    while t.startswith("(") and t.endswith(")"):
        t = t[1:-1].strip()
    return t


def _head(s):
    """Head connective class of a statement: forall / exists / not / let / other."""
    t = _strip(s)
    for k, c in (("∀", "forall"), ("∃", "exists"), ("¬", "not"), ("let ", "let"), ("have ", "let")):
        if t.startswith(k):
            return c
    return "arrow" if _depth0(t, "→") else "other"


def _depth0(t, sym):
    """Count of sym at bracket depth 0."""
    d, n, i = 0, 0, 0
    while i < len(t):
        c = t[i]
        if c in "([{⟨": d += 1
        elif c in ")]}⟩": d -= 1
        elif d == 0 and t.startswith(sym, i): n += 1
        i += 1
    return n


def _shape_ok(st, txt):
    """Cheap structural fit of a pre-proof to the posted statement: same head class (∀ / ∃ / ¬ / let / →) and the
    same negation. (A first-intro arity test was tried and dropped: intro unfolds definitions such as Monotone, so
    it rejected 47 of 293 pre-proofs against their own statements.)"""
    pst, _ = _stmt_of(txt)
    return pst is not None and _head(st) == _head(pst) and _polar(st) == _polar(pst)


def _postcheck(g, key):
    """Compile the fired file in the background (after the PR went out); a failure is logged as POSTCHECK FAIL."""
    import threading, sys as _sys
    def run():
        ok = _build(g, key) is not None
        print(f"preproof: POSTCHECK {'ok' if ok else 'FAIL'} {g.get('id')} key {key}", file=_sys.stderr)
    threading.Thread(target=run, daemon=True).start()


def _polar(s):
    """Outer polarity of a statement: a negated statement (¬ ..., ¬ (...)) never takes a positive pre-proof or back."""
    t = _norm(s)
    while t.startswith("(") and t.endswith(")"):
        t = t[1:-1].strip()
    return t.startswith("¬")


def generate(g, out):
    """Rule: a proof we have is submitted at once, checked or not; CI failures are
    fixed afterwards in the same PR. So: identical statement text skips the Lean equality check, and the
    final compile is skipped (every pre-proof passed compile + the official checker in preready.sh before it
    was pushed; only the theorem header and namespace change here). PRE_FIRE_COMPILE=1 restores the compile."""
    cands = [k for k in _cands(g) if _polar(_stmt_of(_cache["files"][k][1])[0]) == _polar(g.get("statement"))]
    same = [k for k in cands if _norm(_stmt_of(_cache["files"][k][1])[0]) == _norm(g.get("statement") or "")]
    # Exact statement text: fire at once. Matches found only by the rfl equality check (every fire so far: 4 of 5
    # merged or lost a race, 1 failed at intro, PR #20714) also fire at once when a cheap structural check passes
    # (same head connective, same negation); the full compile then runs
    # AFTER firing (POSTCHECK line in the log; CI judges the PR anyway). PRE_EQUAL_GATE=1: compile before firing
    # instead; PRE_EQUAL_FIRE=0: equality path off.
    post = []
    if same:
        # Lead 23:45 UTC 26 Nov: a lemma proof is filed only after a local Lean compile passes (POSTCHECK FAIL on
        # 25447/25465/25464 tonight, each a rejection); PRE_FIRE_COMPILE=0 restores fire-first
        keys, compile_ = same, os.environ.get("PRE_FIRE_COMPILE", "1") == "1"
    elif os.environ.get("PRE_EQUAL_FIRE", "1") == "1":
        keys = [k for k in _equal(g, cands) if _shape_ok(g.get("statement"), _cache["files"][k][1])]
        compile_ = os.environ.get("PRE_EQUAL_GATE", "1") == "1"      # Lead 23:45: compile before filing
        post = [] if compile_ else keys
    else:
        keys, compile_ = [], True
    for k in keys:
        res = _build(g, k) if compile_ else _swap(g, k)
        if res:
            with open(out, "w") as f:
                f.write(res if res.endswith("\n") else res + "\n")
            if k in post:
                _postcheck(g, k)
            return True
    return False


if __name__ == "__main__":
    # selftest (no git, no Lean): exact text fires uncompiled; polarity mismatch never fires; equality-only
    # matches go through the compile (_build), never the bare swap.
    calls = []
    _refresh = lambda: None
    pre = "import PEqualNP.Defs\n\ntheorem PEqualNP.Outside.Pre_K :\n    STMT := by\n  intro n\n  exact foo n\n"
    _cache["files"] = {"pos": ("a" * 40, pre.replace("STMT", "∀ n : ℕ, 7 ≤ n → 7 ≤ n + 1")),
                       "neg": ("b" * 40, pre.replace("STMT", "¬ ∀ n : ℕ, 7 ≤ n → 7 ≤ n + 1"))}
    _equal = lambda g, keys: [k for k in keys]
    _build = lambda g, k: calls.append(("build", k)) or None
    d = tempfile.mkdtemp(); out = os.path.join(d, "o.lean")
    g = {"statement": "∀ n : ℕ, 7 ≤ n → 7 ≤ n + 1", "module": "PEqualNP.Outside.L_meta_1", "imports": ["PEqualNP.Defs"]}
    _env0 = {k: os.environ.get(k) for k in ("PRE_FIRE_COMPILE", "PRE_EQUAL_GATE", "PRE_EQUAL_FIRE")}
    os.environ["PRE_FIRE_COMPILE"] = "0"; os.environ["PRE_EQUAL_GATE"] = "0"     # the fire-first paths
    assert generate(g, out) and "theorem PEqualNP.Outside.L_meta_1" in open(out).read() and not calls, "exact"
    g2 = dict(g, statement="¬ (∀ n : ℕ, 7 ≤ n → 7 ≤ (n + 1))", module="PEqualNP.Outside.L_meta_2")
    _cache["files"].pop("neg")
    assert not generate(g2, out) and not calls, "polarity"
    g3 = dict(g, statement="∀ m : ℕ, 7 ≤ m → 7 ≤ m + 1", module="PEqualNP.Outside.L_meta_3")
    _postcheck = lambda g, k: calls.append(("post", k))
    assert generate(g3, out) and calls == [("post", "pos")], ("equal path fires, compile after", calls)
    calls.clear(); os.environ["PRE_EQUAL_GATE"] = "1"
    assert not generate(g3, out) and calls == [("build", "pos")], ("gate: compile first", calls)
    os.environ["PRE_EQUAL_GATE"] = "0"; calls.clear()
    g4 = dict(g, statement="7 ≤ 8", module="PEqualNP.Outside.L_meta_4")      # head mismatch: intro n cannot run
    assert not generate(g4, out) and not calls, "shape: head"
    os.environ["PRE_EQUAL_FIRE"] = "0"; calls.clear()
    assert not generate(g3, out) and not calls, "equal path off"
    for k, v in _env0.items():
        os.environ.pop(k, None) if v is None else os.environ.__setitem__(k, v)
    calls.clear()                                    # Lead 23:45: the default compiles before filing
    assert not generate(g, out) and calls == [("build", "pos")], ("default: exact text compiles first", calls)
    print("preproof selftest ok")
