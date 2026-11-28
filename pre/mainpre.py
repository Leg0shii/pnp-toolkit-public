#!/usr/bin/env python3
"""mainpre.py: pre-proofs for free. Every hypothesis of an open reduction PR (pre/index.json from
pre/scrape.py) whose statement is already the last theorem of an accepted main file is wrapped as a
pre-proof (the accepted file, renamed into namespace Pre_<key>, its theorem kept as helper `src`, then
`theorem PEqualNP.Outside.Pre : <hypothesis> := by exact src`) and pushed as preproof/<key>.

  python3 pre/mainpre.py [--index pre/index.json] [--dry]

Matching = watch/families/mainmatch.py (same normalised text, or alpha-variant + Lean rfl).
No compile before the push (project rule); the PC prechecks pre-proofs in free time. (w12, 2026-11-25)"""
import importlib.util, json, os, re, subprocess, sys, tempfile

TK = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TREE = os.environ.get("PNP_TREE", "/home/user/pequalnp-proofs")
os.environ.setdefault("PNP_LEAN_DIR", os.path.join(TREE, "lean"))
spec = importlib.util.spec_from_file_location("mm", os.path.join(TK, "watch", "families", "mainmatch.py"))
mm = importlib.util.module_from_spec(spec); spec.loader.exec_module(mm)


def wrap(e, fn):
    key = e["key"]; ku = "Pre_" + key.replace("-", "_")
    r = mm._idx["files"][fn][1]
    T = open(fn, encoding="utf-8").read()
    T = re.sub(re.escape(r["mod"]) + r"(?![0-9A-Za-z])", "PEqualNP.Outside." + ku, T)
    lines = T.split("\n")
    imps = [l for l in lines if l.startswith("import ")]
    body = "\n".join(l for l in lines if not l.startswith("import "))
    ms = list(re.finditer(r"^((?:(?:set_option|open) [^\n]* in\n\s*)*)theorem PEqualNP\.Outside\." + re.escape(ku) + r"\s*:", body, re.M))
    if not ms:
        return None
    m = ms[-1]
    head, tail = body[:m.start()], body[m.start():].replace("theorem PEqualNP.Outside." + ku, "theorem src", 1)
    tail = f"namespace PEqualNP.Outside.{ku}\n" + tail.rstrip() + f"\n\nend PEqualNP.Outside.{ku}\n"
    pl = e["prelude"].split("\n")
    for l in [l for l in pl if l.startswith("import ")]:
        if l not in imps:
            imps.append(l)
    popen = [l for l in pl if l.startswith("open ")]
    credit = f"-- Proof copied from the accepted upstream file {os.path.basename(fn)} (Apache-2.0; credit to its authors)."
    return ("\n".join(imps) + "\n" + credit + "\n" + head.lstrip("\n") + "\n" + tail + "\n" + "\n".join(popen) +
            f"\nopen PEqualNP.Outside.{ku} in\ntheorem PEqualNP.Outside.Pre :\n{e['stmt']} := by\n  exact src\n")


def push(key, txt, note):
    with tempfile.TemporaryDirectory() as d:
        os.makedirs(os.path.join(d, "preproof"))
        p = os.path.join(d, "preproof", key + ".lean")
        open(p, "w").write(txt)
        g = lambda *a, **k: subprocess.run(["git", "-C", TK, *a], capture_output=True, text=True, **k)
        blob = g("hash-object", "-w", p).stdout.strip()
        sub = g("mktree", input=f"100644 blob {blob}\t{key}.lean\n").stdout.strip()
        tree = g("mktree", input=f"040000 tree {sub}\tpreproof\n").stdout.strip()
        c = g("-c", "user.name=Leg0shii", "-c", "user.email=46093332+Leg0shii@users.noreply.github.com",
              "commit-tree", tree, "-m", f"preproof {key} ({note})").stdout.strip()
        for _ in range(3):
            if g("push", "-q", "-f", "origin", f"{c}:refs/heads/preproof/{key}").returncode == 0:
                return True
    return False


def main():
    ip = sys.argv[sys.argv.index("--index") + 1] if "--index" in sys.argv else os.path.join(TK, "pre", "index.json")
    idx = json.load(open(ip))
    have = {l.split("refs/heads/preproof/")[1] for l in subprocess.run(
        ["git", "-C", TK, "ls-remote", "origin", "refs/heads/preproof/*"], capture_output=True, text=True).stdout.splitlines()}
    mm._refresh()
    n = 0
    for key, e in sorted(idx.items()):
        if key in have:
            continue
        g = {"id": key, "statement": " ".join(e["stmt"].split()), "imports": ["PEqualNP.Defs"],
             "module": "PEqualNP.Outside.L_meta_99990", "file": "x"}
        fn = mm._pick(g)
        if not fn:
            continue
        txt = wrap(e, fn)
        if not txt or len(txt.encode()) > 524288 or re.search(r'sorry|native_decide|^#|"', txt, re.M):
            print("SKIP", key, os.path.basename(fn)); continue
        if "--dry" in sys.argv:
            print("WOULD", key, os.path.basename(fn)); continue
        if os.environ.get("PRE_SAVE_DIR"):
            open(os.path.join(os.environ["PRE_SAVE_DIR"], key + ".lean"), "w").write(txt)
        ok = push(key, txt, f"main copy of {os.path.basename(fn)}, unchecked")
        print("PUSHED" if ok else "PUSHFAIL", key, os.path.basename(fn)); n += ok
    print(f"mainpre: {n} pushed")


if __name__ == "__main__":
    main()
