"""phpref: pigeonhole refutation-length rows (clb-1 / pcx batches):

  ∃ π : List (PEqualNP.ProofComplexity.Clause (Fin m × Fin n)), PEqualNP.ProofComplexity.IsRefutation (PEqualNP.ProofComplexity.PHP m n) π ∧ π.length ≤ K
  ¬ (∃ π : ... ≤ K)            and the same with LinClause / IsLinRefutation (Res(⊕)).

m = n + 1 only. Positive rows with K >= construction length (19/58/157/401 for n = 2..5) get the standard
construction as a certificate for k-sandhu's chkR/chkL engine (accepted L-pcx-171/183). Negative rows with
K <= 2|F| - 1 get k-sandhu's Hit argument (accepted L-pcx-176/146) with recomputed critical points.
Everything in between is unknown to us: NOGEN. Generator: table/php/phpgen.py."""
import os, re, sys

NAME = "phpref"
TRUSTED = True
DESC = ("Pigeonhole refutation row: standard construction checked by k-sandhu's accepted certificate engine, or "
        "k-sandhu's accepted critical-point lower bound, with the parameters swapped (credited in the file).")
TK = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(TK, "table", "php"))

R = re.compile(r"^(¬ \()?∃ π : List \(PEqualNP\.ProofComplexity\.(Clause|LinClause) \(Fin (\d+) × Fin (\d+)\)\), "
               r"PEqualNP\.ProofComplexity\.(IsRefutation|IsLinRefutation) \(PEqualNP\.ProofComplexity\.PHP (\d+) (\d+)\) π "
               r"∧ π\.length ≤ (\d+)(\))?$")


def params(s):
    m = R.match(" ".join((s or "").split()))
    if not m:
        return None
    neg = bool(m.group(1))
    if neg != bool(m.group(9)):
        return None
    ct, M, N, rf, M2, N2, K = m.group(2), int(m.group(3)), int(m.group(4)), m.group(5), int(m.group(6)), int(m.group(7)), int(m.group(8))
    if (ct == "Clause") != (rf == "IsRefutation") or (M, N) != (M2, N2) or M != N + 1 or not (2 <= N <= 6):
        return None
    import phpgen
    sysn = "res" if ct == "Clause" else "lin"
    if neg and K <= 2 * phpgen.nax(M, N) - 1:
        return ("low", sysn, M, N, K)
    if not neg and N <= 5 and K >= len(phpgen.construction(N)):
        return ("up", sysn, M, N, K)
    return None


def match(g):
    return params(g.get("statement")) is not None


def build(g):
    p = params(g.get("statement"))
    if not p:
        return None
    import phpgen
    kind, sysn, M, N, K = p
    stmt = " ".join(g["statement"].split())
    f = phpgen.lower if kind == "low" else phpgen.upper
    t = f(sysn, M, N, K, g["module"], stmt)
    if not t:
        return None
    for imp in g.get("imports") or []:
        if not re.search(rf"^import {re.escape(imp)}\s*$", t, re.M):
            t = f"import {imp}\n" + t
    return t


def generate(g, out):
    t = build(g)
    if not t:
        return False
    with open(out, "w") as f:
        f.write(t if t.endswith("\n") else t + "\n")
    return True
