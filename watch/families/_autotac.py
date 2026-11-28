"""autotac: try a battery of closing tactics on the posted statement, in parallel, each with a wall-clock cap.
Catches the cheap steps (a circuit refuted on one input, a small finite check, an arithmetic identity).
No AI. The file is exactly: the step's imports, then the one theorem. native_decide is never used."""
import os, subprocess, concurrent.futures as cf, tempfile, shutil

NAME = "autotac"
TRUSTED = False          # every file still goes through the official checker before a PR
DESC = "Closed by a single standard tactic."
LEAN_DIR = os.environ.get("PNP_LEAN_DIR", "/home/pnp/pequalnp-proofs/lean")   # a built tree (lake build PEqualNP.Defs)
CAP = int(os.environ.get("AUTOTAC_CAP", "90"))        # seconds per tactic
JOBS = int(os.environ.get("AUTOTAC_JOBS", "3"))
MAX_STMT = 6000

TACTICS = [
    "decide",
    "decide +kernel",
    "intro x; revert x; decide +kernel",
    "simp",
    "simp (config := { decide := true })",
    "norm_num",
    "omega",
    "intros; omega",
    "simp_all; omega",
    "aesop",
    "exact?",
]


def match(g):
    return len(g["statement"]) <= MAX_STMT


def text(g, tac):
    imps = "\n".join("import " + m for m in g["imports"])
    return f"{imps}\n\ntheorem {g['module']} : {g['statement']} := by\n  {tac}\n"


def attempt(g, tac):
    d = tempfile.mkdtemp(prefix="autotac-")
    p = os.path.join(d, "T.lean")
    with open(p, "w") as f:
        f.write(text(g, tac))
    try:
        r = subprocess.run(["lake", "env", "lean", p], cwd=LEAN_DIR, capture_output=True, text=True, timeout=CAP)
        out = r.stdout + r.stderr
        # exact? only "succeeds" with a suggestion; we want a file with no error and no sorry/warning about it
        ok = r.returncode == 0 and "error" not in out and "declaration uses 'sorry'" not in out
        if ok and tac == "exact?":
            sug = [l for l in out.splitlines() if "Try this:" in l]
            if not sug:
                return None
            tac = sug[0].split("Try this:", 1)[1].strip()
            if "native" in tac:
                return None
        return tac if ok else None
    except subprocess.TimeoutExpired:
        return None
    finally:
        shutil.rmtree(d, ignore_errors=True)


def generate(g, out):
    with cf.ThreadPoolExecutor(JOBS) as ex:
        futs = {ex.submit(attempt, g, t): t for t in TACTICS}
        for fu in cf.as_completed(futs):
            tac = fu.result()
            if tac:
                for other in futs:
                    other.cancel()
                if "native_decide" in tac:
                    continue
                with open(out, "w") as f:
                    f.write(text(g, tac))
                return True
    return False
