"""cyclerep: the CYCLE_n table family ("CYCLE_# (# by #): no circuit of at most # AND/OR gates ...",
"Cycle family at k = # ..."): statements

  ¬ PEqualNP.Represents.RepSizeAtMost (fun a b : Fin 3n => decide (∃ i : Fin n, ...ring of 2n squares...)) K

k-sandhu's accepted argument (L-meta-9524 / 10055 / 10083, all one parametric file) proves every K <= 7n - 2.
The template table/templates/cycle_rep_L_meta_10055.lean holds every number of that file as a linear function
of n (fitted on n = 7, 11, 13, 15 and checked to reproduce all four merged files byte for byte); this family
fills in n, K and the module. Positive rows ("some circuit of at most K") at K <= 7n - 2 are false (their
twins are proved); K > 7n - 2 is not covered: NOGEN."""
import os, re

NAME = "cyclerep"
TRUSTED = True
DESC = ("Table instance of the CYCLE_n family: k-sandhu's accepted parametric argument (L-meta-10055, "
        "Apache-2.0, credited in the file) with n, the gate bound and the module filled in.")
TK = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
TEMPLATE = os.path.join(TK, "table", "templates", "cycle_rep_L_meta_10055.lean")
NMIN, NMAX = 7, 61


def a_text(n):
    return (f"(fun a b : Fin {3*n} => decide (∃ i : Fin {n}, ((a.val = i.val ∨ a.val = {n} + i.val) ∧ "
            f"(b.val = (i.val + 1) % {n} ∨ b.val = {2*n} + i.val)) ∨ ((b.val = i.val ∨ b.val = {n} + i.val) ∧ "
            f"(a.val = (i.val + 1) % {n} ∨ a.val = {2*n} + i.val))))")


R = re.compile(r"^¬ \(?PEqualNP\.Represents\.RepSizeAtMost \(fun a b : Fin (\d+) => decide \(∃ i : Fin (\d+), .*\) (\d+)\)?$", re.S)


def params(s):
    s = " ".join(s.split())
    m = R.match(s)
    if not m:
        return None
    N3, n, K = int(m.group(1)), int(m.group(2)), int(m.group(3))
    if N3 != 3 * n or n % 2 == 0 or not (NMIN <= n <= NMAX) or K > 7 * n - 2:
        return None
    body = f"PEqualNP.Represents.RepSizeAtMost {a_text(n)} {K}"
    if s not in (f"¬ {body}", f"¬ ({body})"):
        return None
    return n, K


def match(g):
    return params(g.get("statement") or "") is not None


def build(g):
    p = params(g["statement"])
    if not p:
        return None
    n, K = p
    mod = g["module"]
    short = mod.split(".")[-1]
    t = open(TEMPLATE).read()
    t = re.sub(r"⟦(-?\d+),(-?\d+)⟧", lambda m: str(int(m.group(1)) * n + int(m.group(2))), t)
    t = t.replace("⟦K⟧", str(K)).replace("PEqualNP.Outside.L_meta_⟦ID⟧", mod).replace("L_meta_⟦ID⟧", short)
    assert "⟦" not in t
    if n > 15:   # simp on List.ofFn lengths recurses deeper for 6n > 90 inputs
        t = t.replace("private theorem see_pair", "set_option maxRecDepth 100000 in\nprivate theorem see_pair", 1)
    ns = f"namespace {mod}\n"
    t = t.replace(ns, ns + "-- Adapted from k-sandhu's accepted L-meta-10055 (Apache-2.0): same argument, ring size and bound swapped.\n", 1)
    imps = g.get("imports") or []
    for m in imps if isinstance(imps, list) else []:
        if not re.search(rf"^import {re.escape(m)}\s*$", t, re.M):
            t = f"import {m}\n" + t
    stmt = g["statement"].strip()
    return t.rstrip("\n") + f"\n\ntheorem {mod} :\n{stmt} := by\n  exact {mod}.forced_bound\n"


def generate(g, out):
    txt = build(g)
    if not txt:
        return False
    with open(out, "w") as f:
        f.write(txt)
    return True
