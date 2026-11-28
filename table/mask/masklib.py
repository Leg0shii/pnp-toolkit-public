"""masklib.py: circuits for the bipartite-mask steps (Lead d50)
  ∃ C : Circuit, FanInTwo C ∧ C.size ≤ k ∧ Represents (fun u v : Fin N => (M : ℕ).testBit (c * u.val + v.val)) C
Represents = right on every input with exactly one left and one right vertex on (inputs 0..N-1 left, N..2N-1 right).
lib.json: {"N:table": {"gates": [[op, [wires]], ...], "out": w, "src": ...}}, table = the N*N bits row by row as 0/1.
Lookup tries every row and column order and the transpose (relabelled inputs) and the complement (+1 NOT); every
circuit found is checked here on all N*N promise inputs before it is used.
  masklib.py harvest DIR...     add the witnesses of merged files (lean/PEqualNP/Outside) to lib.json
  masklib.py stats              sizes in lib.json"""
import itertools, json, os, re, sys

D = os.path.dirname(os.path.abspath(__file__))
LIB = os.path.join(D, "lib.json")
R = re.compile(r"^∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.FanInTwo C ∧ C\.size ≤ (\d+) ∧ "
               r"PEqualNP\.Represents\.Represents \(fun u v : Fin (\d+) => \((\d+) : ℕ\)\.testBit \((\d+) \* u\.val \+ v\.val\)\) C$")
OPS = ("and", "or", "not")


def parse(st):
    m = R.match((st or "").strip())
    if not m:
        return None
    k, n, M, c = map(int, m.groups())
    if not 1 <= n <= 8:
        return None
    return {"k": k, "n": n, "M": M, "c": c, "table": table(n, M, c)}


def table(n, M, c):
    return tuple((M >> (c * u + v)) & 1 for u in range(n) for v in range(n))


def key(n, T):
    return "%d:%s" % (n, "".join(map(str, T)))


def evalc(n, gates, out, u, v):
    w = [int(i == u) for i in range(n)] + [int(j == v) for j in range(n)]
    for op, ins in gates:
        x = [w[i] if 0 <= i < len(w) else 0 for i in ins]
        w.append(int(all(x)) if op == "and" else int(any(x)) if op == "or" else int(not (x[0] if x else 0)))
    return w[out] if 0 <= out < len(w) else 0


def check(n, T, gates, out):
    """FanInTwo (AND/OR/NOT, at most two inputs) and right on all n*n promise inputs"""
    if any(op not in OPS or len(ins) > 2 for op, ins in gates):
        return False
    return all(evalc(n, gates, out, u, v) == T[u * n + v] for u in range(n) for v in range(n))


def relabel(n, gates, out, pi):
    """input wire i -> pi[i]; gate wires unchanged"""
    f = lambda i: pi[i] if i < 2 * n else i
    return [[op, [f(i) for i in ins]] for op, ins in gates], f(out)


def load(path=LIB):
    try:
        return json.load(open(path))
    except Exception:
        return {}


def lookup(n, T, libs):
    """smallest checked circuit (gates, out, how) for table T, from the libs (dicts), or None"""
    best = None
    perms = list(itertools.permutations(range(n))) if n <= 5 else [tuple(range(n))]
    keys = {}
    for L in libs:
        for k in L:
            if k.startswith("%d:" % n):
                keys.setdefault(k, L[k])
    if not keys:
        return None
    for tr in (False, True):
        for s in perms:
            for t in perms:
                # B(a, b) = T(s a, t b) (or transposed); a stored circuit for B relabelled gives T
                B = tuple(T[(s[a] * n + t[b]) if not tr else (t[b] * n + s[a])] for a in range(n) for b in range(n))
                for neg in (False, True):
                    BB = tuple(1 - x for x in B) if neg else B
                    e = keys.get(key(n, BB))
                    if e is None or (best and len(e["gates"]) + neg >= len(best[0])):
                        continue
                    if not tr:
                        pi = [s[i] for i in range(n)] + [n + t[j] for j in range(n)]
                    else:
                        pi = [n + s[i] for i in range(n)] + [t[j] for j in range(n)]
                    g, o = relabel(n, e["gates"], e["out"], pi)
                    if neg:
                        g = g + [["not", [o]]]; o = 2 * n + len(g) - 1
                    if check(n, T, g, o):
                        best = (g, o, "lib %s%s%s" % (e.get("src", "?"), " T" if tr else "", " +NOT" if neg else ""))
    return best


def emit(gid, st, gates, out):
    mod = gid.replace("-", "_")
    gs = ", ".join("⟨.%s, [%s]⟩" % (op, ", ".join(map(str, ins))) for op, ins in gates)
    return f"""import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.{mod}

def witness : Circuit :=
  ⟨[{gs}], {out}⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1,
    passed.2⟩

end PEqualNP.Outside.{mod}

open PEqualNP.Outside.{mod} in
theorem PEqualNP.Outside.{mod} : {st} := by
  exact ⟨witness, witnessFit, by decide, by decide +kernel⟩
"""


_OP = r"(?:\.|GateOp\.|PEqualNP\.CircuitLowerBounds\.GateOp\.)(and|or|not)"
GATE = re.compile(r"⟨\s*" + _OP + r"\s*,\s*\[([\d,\s]*)\]\s*⟩|\{\s*op\s*:=\s*" + _OP + r"\s*,\s*inputs\s*:=\s*\[([\d,\s]*)\]\s*\}")
OUT = re.compile(r"^\s*\]\s*(?:,\s*(\d+)\s*⟩|,?\s*output\s*:=\s*(\d+))")
THM = re.compile(r"theorem PEqualNP\.Outside\.L_meta_\d+\s*:\s*\(?\s*(∃ C : .*? C)\s*\)?\s*:=", re.S)


def circuits(txt):
    """every gate list in the file (consecutive gate literals) with the output wire written after it"""
    ms = list(GATE.finditer(txt)); out = []; i = 0
    while i < len(ms):
        j = i
        while j + 1 < len(ms) and re.fullmatch(r"[\s,]*", txt[ms[j].end():ms[j + 1].start()]):
            j += 1
        gs = [[m.group(1) or m.group(3), [int(x) for x in (m.group(2) if m.group(1) else m.group(4)).replace(" ", "").replace("\n", "").split(",") if x.strip()]]
              for m in ms[i:j + 1]]
        o = OUT.match(txt[ms[j].end():ms[j].end() + 80])
        if o:
            out.append((gs, int(o.group(1) or o.group(2))))
        i = j + 1
    return out


def harvest_text(txt, src, L):
    m = THM.search(txt)
    if not m:
        return 0
    p = parse(" ".join(m.group(1).split()))
    if not p:
        return 0
    n = p["n"]; T = p["table"]; best = None
    for gates, o in circuits(txt):
        if check(n, T, gates, o) and (best is None or len(gates) < len(best[0])):
            best = (gates, o)
    if not best:
        return 0
    k = key(n, T)
    if k in L and len(L[k]["gates"]) <= len(best[0]):
        return 0
    L[k] = {"gates": best[0], "out": best[1], "src": src}
    return 1


if __name__ == "__main__":
    a = sys.argv[1:]
    if a and a[0] == "harvest":
        L = load(); n = 0
        for d in a[1:]:
            for f in sorted(os.listdir(d)):
                if f.endswith(".lean"):
                    n += harvest_text(open(os.path.join(d, f), errors="replace").read(), f[:-5].replace("_", "-"), L)
        json.dump(L, open(LIB + ".tmp", "w"), sort_keys=True); os.replace(LIB + ".tmp", LIB)
        print("added", n, "entries", len(L))
    elif a and a[0] == "stats":
        import collections
        L = load(); print(len(L), sorted(collections.Counter((k.split(":")[0], len(v["gates"])) for k, v in L.items()).items()))
