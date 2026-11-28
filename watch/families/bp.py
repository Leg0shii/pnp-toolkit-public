"""bp: branching-program FIND steps, `PEqualNP.BranchingProgram.HasBPSize n (fun x : Fin n → Bool => BODY) s`
(upstream Defs/BranchingProgram + Library/Helpers/ReplayBP, #22022; Lead d34).
Proof (table/bp/genbp.py): the step's function is evaluated from the statement text, a minimum reduced OBDD over
variable orders (exact up to 11 inputs, sifting above) is the program, and hasBPSize_of_colReplay P (by decide +kernel)
checks it (template compiled on upstream 98dc0227, team/bp/RESULT.md). Needs the gap to list the ReplayBP helper
(else NOGEN 'helper not listed'). Negative sides (False/¬) never match. A step is tried once.
Self-test: python3 watch/families/bp.py STMT_FILE."""
import json, os, re, subprocess, sys, tempfile

NAME = "bp"
TRUSTED = True
BACKGROUND = True        # sifting on 13+ inputs can take minutes
TIMEOUT = int(os.environ.get("BP_SECONDS", "600"))
DESC = "Branching-program size step: a minimum OBDD (best variable order) checked by one decide +kernel through the ReplayBP helper."
TK = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
GEN = os.path.join(TK, "table", "bp", "genbp.py")
HELPER = "PEqualNP.Library.Helpers.ReplayBP"
MAXB = 524288
_TRIED = os.path.join(os.environ.get("WATCH_HOME", os.path.expanduser("~/pnp-desk/watch")), "bp_tried.json")
R = re.compile(r"^(?:PEqualNP\.BranchingProgram\.)?HasBPSize\s+(\d+)\s+\(fun\s+x\s*:\s*Fin\s+\1\s*→\s*Bool\s*=>.*\)\s+\d+$", re.S)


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


def ok(g):
    if (g.get("title") or "").startswith("False"):
        return False
    return bool(R.match(" ".join((g.get("statement") or "").split())))


def match(g):
    return g.get("id") not in _tried() and ok(g)


def generate(g, out):
    _mark(g["id"])
    if HELPER not in str(g.get("imports", "")):
        print("bp: NOGEN", g.get("id"), "helper not listed:", g.get("imports"), file=sys.stderr)
        return False
    d = tempfile.mkdtemp(prefix="bp_")
    sp = os.path.join(d, "stmt.txt"); open(sp, "w").write(g["statement"])
    mod = g.get("module", "").split(".")[-1] or g["id"].replace("-", "_")
    try:
        r = subprocess.run([sys.executable, GEN, sp, mod, out], capture_output=True, text=True, timeout=TIMEOUT)
    except subprocess.TimeoutExpired:
        print("bp: NOGEN", g.get("id"), "timeout", file=sys.stderr)
        return False
    if r.returncode or not os.path.exists(out):
        print("bp: NOGEN", g.get("id"), ((r.stderr or r.stdout).strip().splitlines() or ["failed"])[-1][:150], file=sys.stderr)
        return False
    if os.path.getsize(out) > MAXB:
        print("bp: oversize", g.get("id"), os.path.getsize(out), file=sys.stderr)
        os.remove(out)
        return False
    return out


if __name__ == "__main__":
    st = open(sys.argv[1]).read().strip()
    g = {"id": "L-meta-999999", "module": "PEqualNP.Outside.L_meta_999999", "statement": st, "imports": [HELPER, "PEqualNP.Defs"]}
    os.environ.setdefault("WATCH_HOME", tempfile.mkdtemp())
    print("match", match(g)); out = os.path.join(tempfile.mkdtemp(), "L_meta_999999.lean")
    print("generate", generate(g, out))
