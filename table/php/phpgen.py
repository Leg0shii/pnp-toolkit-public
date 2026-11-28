"""phpgen: pigeonhole refutation rows (PHP m n, m = n + 1) in resolution and Res(xor).

upper(sys, m, n, K, mod, stmt): the standard construction (Q_k(T) induction, k(k+1) lines per clause;
  19 / 58 / 157 / 401 lines for n = 2 / 3 / 4 / 5) as a certificate for k-sandhu's chkR / chkL engine
  (accepted L-pcx-171 / L-pcx-183, Apache-2.0). Valid when K >= construction length.
lower(sys, m, n, K, mod, stmt): k-sandhu's Hit argument (accepted L-pcx-176 / L-pcx-146): every axiom has a
  critical point, so a refutation has at least 2|F| lines. Valid when K <= 2|F| - 1.
sys: 'res' (Clause, IsRefutation) or 'lin' (LinClause, IsLinRefutation)."""
import os, itertools
D = os.path.dirname(os.path.abspath(__file__))


def nax(m, n):
    return m + n * m * (m - 1) // 2


def construction(n, m=None):
    """oldest-first list of (clause frozenset of ((i,j),bool), kind, data); kind 'ax' or 'res' (p, q, v):
    p holds (v,true), q holds (v,false)."""
    m = m or n + 1
    assert m == n + 1
    L, idx = [], {}

    def add(c, kind, data=None):
        c = frozenset(c)
        if c in idx:
            return idx[c]
        L.append((c, kind, data)); idx[c] = len(L) - 1
        return idx[c]

    def ax(c):
        return add(c, "ax")

    def res(p, q, v):
        cp, cq = L[p][0], L[q][0]
        assert (v, True) in cp and (v, False) in cq
        return add((cp - {(v, True)}) | (cq - {(v, False)}), "res", (p, q, v))
    H = list(range(n))
    # pigeons used in order m-1, m-2, ..., 0 ; S_k = last k pigeons
    order = list(range(m - 1, -1, -1))
    Q = {}
    for T in itertools.combinations(H, n):   # k = 1
        Q[frozenset(T)] = ax({((order[0], j), True) for j in H})
    for k in range(1, m):
        p = order[k]; S = order[:k]; newQ = {}
        for T in itertools.combinations(H, n - k):
            T = frozenset(T)
            cur = ax({((p, j), True) for j in H})
            for h in H:
                if h in T:
                    continue
                # from Q_k(T + h): resolve away x_ih (i in S) with hole axioms -x_ih v -x_ph
                c = Q[T | {h}]
                for i in S:
                    if ((i, h), True) in L[c][0]:
                        a = ax({((i, h), False), ((p, h), False)})
                        c = res(c, a, (i, h))
                # c = -x_ph v Q_k(T) literals ; resolve with cur on x_ph
                cur = res(cur, c, (p, h))
            newQ[T] = cur
        Q = newQ
    assert L[Q[frozenset()]][0] == frozenset()
    return L


def _lit(l):
    (i, j), b = l
    return f"(({i}, {j}), {'true' if b else 'false'})"


def _clause(c, lin):
    if not c:
        return "∅"
    ls = sorted(c)
    if lin:
        return "{" + ", ".join(f"({{({i}, {j})}}, {'true' if b else 'false'})" for (i, j), b in ls) + "}"
    return "{" + ", ".join(_lit(l) for l in ls) + "}"


def upper(sys, m, n, K, mod, stmt, imports=("PEqualNP.Defs",)):
    L = construction(n, m)
    if len(L) > K:
        return None
    lin = sys == "lin"
    N = len(L); rows = []
    for c_ in range(N):
        pidx = N - 1 - c_
        c, kind, data = L[pidx]
        if kind == "ax":
            if lin:
                rows.append(f"  ({_clause(c, True)}, .ax {_clause(c, False)})")
            else:
                rows.append(f"  ({_clause(c, False)}, none)")
        else:
            p, q, v = data
            ip, iq = pidx - 1 - p, pidx - 1 - q
            if lin:   # chkL .rs i j f: (f,false) in line i, (f,true) in line j
                rows.append(f"  ({_clause(c, True)}, .rs {iq} {ip} {{({v[0]}, {v[1]})}})")
            else:     # chkR (i, j, v): (v,true) in line i, (v,false) in line j
                rows.append(f"  ({_clause(c, False)}, some ({ip}, {iq}, ({v[0]}, {v[1]})))")
    short = mod.split(".")[-1]
    eng = open(os.path.join(D, "up_engine.lean")).read().replace("@@MOD@@", short)
    V = f"Fin {m} × Fin {n}"
    ty = f"List (LinClause ({V}) × Step ({V}))" if lin else f"List (Clause ({V}) × Option (ℕ × ℕ × ({V})))"
    chk = "chkL" if lin else "chkR"
    CT = "LinClause" if lin else "Clause"
    A = f"PEqualNP.Outside.{short}_aux"
    out = eng.rstrip("\n").replace("-- resolution lines", "-- Engine and checker: k-sandhu's accepted L-pcx-171 / L-pcx-183 (Apache-2.0); certificate: the standard construction.\n-- resolution lines", 1)
    out += f"\n\ndef cert : {ty} := [\n" + ",\n".join(rows) + "]\n\n"
    out += f"set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem hc : {chk} (axPHP {m} {n}) cert = true := by decide +kernel\n\n"
    out += f"set_option maxRecDepth 100000 in\ntheorem hm : (∅ : {CT} ({V})) ∈ cert.map Prod.fst := by decide +kernel\n\n"
    out += f"set_option maxRecDepth 100000 in\ntheorem hl : (cert.map Prod.fst).length ≤ {K} := by decide +kernel\n\nend {A}\n\n"
    out += (f"theorem {mod} : {stmt} := by\n  exact ⟨{A}.cert.map Prod.fst, ⟨{A}.{chk}_sound _ ({A}.axPHP {m} {n}) "
            f"({A}.axPHP_sound {m} {n}) _ {A}.hc, {A}.hm⟩, {A}.hl⟩\n")
    return out


def critical_points(m, n):
    """per axiom (pigeons 0..m-1, then hole axioms (i<i',j) in index order) a list of assignments (bitmask,
    bit n*i+j) falsifying that axiom only."""
    def mask(assign):
        return sum(1 << (n * i + j) for i, j in assign)
    axs = [("P", i) for i in range(m)]
    hidx = {}
    for i, i2 in itertools.combinations(range(m), 2):
        for j in range(n):
            hidx[(i, i2, j)] = len(axs); axs.append(("H", i, i2, j))
    pts = []
    for a in axs:
        if a[0] == "P":
            others = [x for x in range(m) if x != a[1]]
            perms = list(itertools.permutations(range(n)))
            # pick up to 4 permutations: cyclic shifts so that every (i,j) varies
            sel = [tuple((s + t) % n for t in range(n)) for s in range(n)]
            pts.append([mask(zip(others, p)) for p in sel])
        else:
            _, i, i2, j = a
            others = [x for x in range(m) if x not in (i, i2)]
            holes = [h for h in range(n) if h != j]
            pts.append([mask([(i, j), (i2, j)] + list(zip(others, holes)))])
    return axs, hidx, pts


def _falsifies(m, n, mk, a):
    x = lambda i, j: (mk >> (n * i + j)) & 1
    if a[0] == "P":
        return all(x(a[1], j) == 0 for j in range(n))
    _, i, i2, j = a
    return x(i, j) == 1 and x(i2, j) == 1


def lower(sys, m, n, K, mod, stmt, imports=("PEqualNP.Defs",)):
    F = nax(m, n)
    if K > 2 * F - 1:
        return None
    axs, hidx, pts = critical_points(m, n)
    for k, a in enumerate(axs):      # sanity: each point falsifies exactly axiom k
        for mk in pts[k]:
            assert [b for b in axs if _falsifies(m, n, mk, b)] == [a]
    for i in range(m):               # factV
        for j in range(n):
            assert any(len({(mk >> (n * i + j)) & 1 for mk in pl}) == 2 for pl in pts)
    short = mod.split(".")[-1]
    hl = []
    for i in range(m):
        for i2 in range(m):
            for j in range(n):
                hl.append(0 if i == i2 else hidx[(min(i, i2), max(i, i2), j)])
    data = (f"abbrev W := Fin {m} × Fin {n}\n"
            f"def asg (m : ℕ) : W → Bool := fun v => m.testBit ({n} * v.1.val + v.2.val)\n"
            f"def ptl : List (List ℕ) := {pts!r}\n"
            f"def pts (k : Fin {F}) : List ℕ := ptl.getD k.val []\n"
            f"def Pt (k : Fin {F}) (a : W → Bool) : Prop := ∃ m ∈ pts k, a = asg m\n"
            f"def hidx : List ℕ := {hl!r}\n"
            f"def kH (i i' : Fin {m}) (j : Fin {n}) : Fin {F} := ⟨(hidx.getD ({m * n} * i.val + {n} * i'.val + j.val) 0) % {F}, Nat.mod_lt _ (by norm_num)⟩\n"
            f"def kP (i : Fin {m}) : Fin {F} := ⟨i.val, by omega⟩\n\n")
    pre = open(os.path.join(D, "low_pre.lean")).read().replace("@@MOD@@", short)
    pre = pre.replace("open PEqualNP.ProofComplexity", "-- k-sandhu's accepted Hit argument (L-pcx-176 / L-pcx-146, Apache-2.0); critical points recomputed.\nopen PEqualNP.ProofComplexity", 1)
    post = open(os.path.join(D, "low_post_lin.lean")).read()
    post = post.replace("@@MOD@@", short).replace("@@NF@@", str(F)).replace("@@M@@", str(m)).replace("@@N@@", str(n)).replace("@@K@@", str(K))
    post = post[:post.index("\ntheorem PEqualNP.Outside.")]
    if sys == "res":
        pre = pre.rstrip("\n") + "\n\n" + open(os.path.join(D, "low_embed.lean")).read()
        fin = (f"\ntheorem {mod} : {stmt} := by\n  rintro ⟨π, ⟨h1, h2⟩, h3⟩\n"
               f"  have := {mod}.low {mod}.FF {mod}.Pt {mod}.HH {mod}.hF1 {mod}.exP {mod}.hVV\n"
               f"    ({mod}.embed _ h1) (List.mem_map.2 ⟨∅, h2, rfl⟩)\n"
               f"  rw [Fintype.card_fin, List.length_map] at this\n  omega\n")
    else:
        fin = (f"\ntheorem {mod} : {stmt} := by\n  rintro ⟨π, ⟨h1, h2⟩, h3⟩\n"
               f"  have := {mod}.low {mod}.FF {mod}.Pt {mod}.HH {mod}.hF1 {mod}.exP {mod}.hVV h1 h2\n"
               f"  rw [Fintype.card_fin] at this\n  omega\n")
    return pre.rstrip("\n") + "\n\n" + data + post.rstrip("\n") + "\n" + fin


if __name__ == "__main__":
    for n in (2, 3, 4, 5):
        print(n, len(construction(n)), nax(n + 1, n))
