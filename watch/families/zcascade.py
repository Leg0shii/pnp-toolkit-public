"""cascade (Lead d44): concrete facts with no circuit in them (plane / Singer-line steps like L-meta-18823, 18825, 18876,
whose merged files are 489-582 bytes). File = the step's imports + the statement verbatim + one generic tactic cascade
(the shape of those merged files). This family COMPILES before it hands a file on (the one exception to push-first:
the files are cheap): 120 s cap, at most 2 compiles at once across processes, axioms checked. No compile = NOGEN.
Fires only on NEW steps (id above CASCADE_FLOOR, default 18940 = highest id posted at 06:55 UTC 26 Nov) whose statement
is under 2 KB and names no Circuit / HasCircuitSize / RepSize / Represents (other families own those).
The file name starts with z so every other family is asked first (first match wins).
Self-test: python3 watch/families/zcascade.py  (text only; with PNP_LEAN_DIR set and SMOKE=1 it compiles
the three merged examples)."""
import fcntl, json, os, re, subprocess, sys, tempfile, shutil, time

NAME = "zcascade"    # bggen loads watch/families/<NAME>.py
TRUSTED = True           # compiled here before the hand-on
BACKGROUND = True        # a compile takes up to CAP seconds
DESC = "Concrete finite fact closed by a generic tactic cascade (rfl / omega / grind / simp_all / decide), compiled before the PR."
TK = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
LEAN_DIR = os.environ.get("PNP_LEAN_DIR", "/home/pnp/pequalnp-proofs/lean")
HOME = os.environ.get("WATCH_HOME", os.path.expanduser("~/pnp-desk/watch"))
CAP = int(os.environ.get("CASCADE_CAP", "120"))
SLOTS = int(os.environ.get("CASCADE_SLOTS", "2"))
FLOOR = int(os.environ.get("CASCADE_FLOOR", "18940"))
MAXB = 2048
_TRIED = os.path.join(HOME, "cascade_tried.json")
BAD = re.compile(r"Circuit|HasCircuitSize|RepSize|Represents|sorry|native_decide")

CASCADE = """  first
  | solve | rfl
  | solve | intros; assumption
  | solve | intro prior; intros; apply prior <;> first | assumption | exact le_rfl | omega
  | solve | dsimp only; intros; grind only
  | solve | intros; omega
  | solve | simp_all
  | solve | decide +revert +kernel
"""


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


def _idn(g):
    try:
        return int(str(g.get("id", "")).rsplit("-", 1)[1])
    except Exception:
        return 0


def match(g):
    st = g.get("statement") or ""
    return (_idn(g) > FLOOR and g.get("id") not in _tried() and 0 < len(st.encode()) < MAXB and not BAD.search(st)
            and '"' not in st and not re.search(r"^\s*#", st, re.M))


def text(g):
    imps = "\n".join("import " + m for m in (g.get("imports") or ["PEqualNP.Defs"]))
    return f"{imps}\n\nset_option maxHeartbeats 10000 in\ntheorem {g['module']} : {g['statement'].strip()} := by\n{CASCADE}"


def _slot():
    """one of SLOTS lock files (blocking up to CAP s); returns the open file or None"""
    os.makedirs(HOME, exist_ok=True)
    t0 = time.time()
    while time.time() - t0 < CAP:
        for i in range(SLOTS):
            f = open(os.path.join(HOME, "cascade.slot%d" % i), "w")
            try:
                fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
                return f
            except OSError:
                f.close()
        time.sleep(1)
    return None


def compile_ok(txt, module):
    d = tempfile.mkdtemp(prefix="cascade-")
    lk = _slot()
    if lk is None:
        return False, "no slot"
    try:
        p = os.path.join(d, "T.lean")
        with open(p, "w") as f:
            f.write(txt + f"\n#print axioms {module}\n")
        cmd = ["nice", "-n", "5", "lake", "env", "lean", p]
        lc = os.path.join(TK, "lcap.sh")
        if os.path.exists(lc):
            cmd = [lc, os.environ.get("CASCADE_LCAP", "4")] + cmd
        r = subprocess.run(cmd, cwd=LEAN_DIR, capture_output=True, text=True, timeout=CAP)
        out = r.stdout + r.stderr
        ax = re.findall(r"depends on axioms: \[([^\]]*)\]", out)
        axok = "does not depend on any axioms" in out or (
            ax and set(a.strip() for a in ax[-1].split(",")) <= {"propext", "Classical.choice", "Quot.sound"})
        ok = r.returncode == 0 and "error" not in out and "sorry" not in out and bool(axok)
        return ok, (out.strip().splitlines() or [""])[0][:150]
    except subprocess.TimeoutExpired:
        return False, "timeout %d s" % CAP
    finally:
        lk.close()
        shutil.rmtree(d, ignore_errors=True)


def generate(g, out):
    _mark(g["id"])
    txt = text(g)
    t0 = time.time()
    ok, why = compile_ok(txt, g["module"])
    if not ok:
        print("cascade: NOGEN", g["id"], why, file=sys.stderr)
        return False
    with open(out, "w") as f:
        f.write(txt)
    print("cascade:", g["id"], "compiled", round(time.time() - t0, 1), "s", file=sys.stderr)
    return out


EXAMPLES = [
    ("L-meta-18823", ["PEqualNP.Defs"], "∀ (x1 x2 : Fin (13 : ℕ)), x1 ∈ PEqualNP.HeptadCover.singerLines3 x2 ↔ -x2 ∈ PEqualNP.HeptadCover.singerLines3 (-x1)"),
    ("L-meta-18825", ["PEqualNP.Defs"], "∀ (x1 x2 : Fin (13 : ℕ)), x1 ∈ PEqualNP.HeptadCover.singerLines3 x2 ↔ x1 = x2 ∨ x1 = x2 + (1 : Fin (13 : ℕ)) ∨ x1 = x2 + (3 : Fin (13 : ℕ)) ∨ x1 = x2 + (9 : Fin (13 : ℕ))"),
    ("L-meta-18876", ["Mathlib.Data.Fin.Basic"], "∃ (x1 : Fin (12 : ℕ)) (x2 : Fin (13 : ℕ)), x1.succ = x2 ∨ x1.succ = x2 + (1 : Fin ((12 : ℕ) + (1 : ℕ))) ∨ x1.succ = x2 + (3 : Fin ((12 : ℕ) + (1 : ℕ))) ∨ x1.succ = x2 + (9 : Fin ((12 : ℕ) + (1 : ℕ)))"),
]

if __name__ == "__main__":
    ref = os.path.join(TK, "watch", "families", "_cascade_ref")
    for gid, imps, st in EXAMPLES:
        g = {"id": gid, "imports": imps, "statement": st, "module": "PEqualNP.Outside." + gid.replace("-", "_"), "title": ""}
        assert not match(g)                     # below the floor
        FLOOR = 0
        assert match(g), gid
        FLOOR = int(os.environ.get("CASCADE_FLOOR", "18940"))
        r = os.path.join(ref, gid.replace("-", "_") + ".lean")
        if os.path.exists(r):
            assert text(g) == open(r).read(), gid + " differs from the merged file"
        if os.environ.get("SMOKE") == "1":
            print(gid, compile_ok(text(g), g["module"]))
    assert not match({"id": "L-meta-99999", "statement": "∀ C : PEqualNP.CircuitLowerBounds.Circuit, C.size = C.size", "module": "M"})
    print("cascade selftest ok")
