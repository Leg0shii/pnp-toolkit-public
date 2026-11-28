"""xorrep: the exclusive-OR graph on n a side (A u v = xor (u = i) (v = j)), one-a-side Represents rows.

  ¬ (PEqualNP.Represents.RepSizeAtMost (fun u v : Fin n => xor (decide (u = i)) (decide (v = j))) K), K <= 2n - 2
      willakone's accepted-shape argument (L-meta-19127, lemma xor_lb, every n >= 2, i, j) with the bound lowered.
  ∃ C : Circuit, FanInTwo C ∧ C.size ≤ K ∧ Represents (fun u v : Fin n => xor ...) C, K >= 4
      the circuit (x_i OR y_j) AND NOT (x_i AND y_j), checked by decide.
Template: table/templates/xor_rep_L_meta_19127.lean (19127's helper lemmas verbatim, namespace renamed)."""
import os, re

NAME = "xorrep"
TRUSTED = True
DESC = ("Exclusive-OR graph on n a side: willakone's accepted argument (L-meta-19127, Apache-2.0, credited) "
        "for the no-circuit rows; an explicit 4-gate AND/OR/NOT circuit checked by decide for the existence rows.")
TK = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
TEMPLATE = os.path.join(TK, "table", "templates", "xor_rep_L_meta_19127.lean")
NMAX = 64
POS = os.environ.get("XORREP_POS") == "1"   # existence rows belong to w12's upper-bound files; off by default
A = r"\(fun u v : Fin (\d+) => xor \(decide \(u = (\d+)\)\) \(decide \(v = (\d+)\)\)\)"
RNEG = re.compile(r"^¬ \(?PEqualNP\.Represents\.RepSizeAtMost " + A + r" (\d+)\)?$")
RPOS = re.compile(r"^∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.FanInTwo C ∧ C\.size ≤ (\d+) ∧ "
                  r"PEqualNP\.Represents\.Represents " + A + r" C$")


def params(s):
    s = " ".join((s or "").split())
    m = RNEG.match(s)
    if m:
        n, i, j, K = map(int, m.groups())
        if 2 <= n <= NMAX and i < n and j < n and K <= 2 * n - 2:
            return "neg", n, i, j, K
        return None
    m = RPOS.match(s)
    if m:
        K, n, i, j = map(int, m.groups())
        if POS and 1 <= n <= NMAX and i < n and j < n and K >= 4:
            return "pos", n, i, j, K
    return None


def match(g):
    return params(g.get("statement")) is not None


def fast(g):
    return True   # pure templating (< 0.1 s): run inline in the 5 s fast lane, no background job


def build(g):
    p = params(g.get("statement"))
    if not p:
        return None
    kind, n, i, j, K = p
    mod = g["module"]
    stmt = g["statement"].strip()
    imps = g.get("imports") or ["PEqualNP.Defs"]
    head = "".join(f"import {m}\n" for m in imps)
    if kind == "neg":
        t = open(TEMPLATE).read().replace("⟦AUX⟧", mod + "_aux")
        t = re.sub(r"^import .*\n", "", t, flags=re.M)
        t = head + "\n-- Helper lemmas and xor_lb: willakone's L-meta-19127 (Apache-2.0), unchanged; only n, i, j and the bound differ.\n" + t.lstrip("\n")
        return (t.rstrip("\n") + f"\n\ntheorem {mod} :\n    {stmt} := by\n"
                f"  intro h\n  obtain ⟨C, hM, hs, hR⟩ := h\n"
                f"  exact {mod}_aux.xor_lb {n} ({i} : Fin {n}) ({j} : Fin {n}) (by norm_num) ⟨C, hM, by omega, hR⟩\n")
    a, b = i, n + j
    gates = (f"[⟨.or, [{a}, {b}]⟩, ⟨.and, [{a}, {b}]⟩, ⟨.not, [{2*n+1}]⟩, ⟨.and, [{2*n}, {2*n+2}]⟩]")
    return (head + "\nopen PEqualNP.CircuitLowerBounds in\n"
            f"theorem {mod} :\n    {stmt} := by\n"
            f"  refine ⟨⟨{gates}, {2*n+3}⟩, ?_, by decide, by decide⟩\n"
            f"  intro g hg\n  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg\n"
            f"  rcases hg with rfl | rfl | rfl | rfl <;> simp\n")


def generate(g, out):
    txt = build(g)
    if not txt:
        return False
    with open(out, "w") as f:
        f.write(txt)
    return True
