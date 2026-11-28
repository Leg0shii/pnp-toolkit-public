"""props.py: graph properties on v vertices as DNFs over the C(v,2) edge inputs (lex order 01, 02, ..., 12, ...; the
maker's order, checked on L-meta-18870), for staging lib.json before a ladder lists.
  props.py list                      names
  props.py stmt NAME B               a maker-shaped statement (for tests)
  props.py stage NAME SECS [PROCS]   structural build + resynthesis, best circuit into lib.json"""
import itertools, json, os, sys, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp


def edges(v):
    E = list(itertools.combinations(range(v), 2))
    return E, {e: i for i, e in enumerate(E)}


def _pairs(S):
    return itertools.combinations(sorted(S), 2)


def _partitions(v, k):
    """set partitions of range(v) into at most k blocks"""
    def rec(i, blocks):
        if i == v:
            yield [list(b) for b in blocks]; return
        for b in blocks:
            b.append(i); yield from rec(i + 1, blocks); b.pop()
        if len(blocks) < k:
            blocks.append([i]); yield from rec(i + 1, blocks); blocks.pop()
    yield from rec(0, [])


def _minimal(terms):
    """drop terms that contain another term (as literal sets)"""
    ts = sorted({frozenset(t) for t in terms}, key=len); keep = []
    for t in ts:
        if not any(k <= t for k in keep):
            keep.append(t)
    return [sorted(t) for t in keep]


def dnf(name):
    """terms: lists of (var, positive) for property NAME = kind_v[_k]"""
    parts = name.split("_"); kind = parts[0]; v = int(parts[1][1:]); k = int(parts[2]) if len(parts) > 2 else None
    E, ix = edges(v); T = []
    if kind == "indep":          # some k vertices with no edge among them
        T = [[(ix[e], False) for e in _pairs(S)] for S in itertools.combinations(range(v), k)]
    elif kind == "clique":       # some k vertices, all edges present
        T = [[(ix[e], True) for e in _pairs(S)] for S in itertools.combinations(range(v), k)]
    elif kind == "col":          # k-colourable (col_v6_2 = bipartite)
        T = [[(ix[e], False) for b in P for e in _pairs(b)] for P in _partitions(v, k)]
    elif kind == "cover":        # vertex cover of size <= k
        T = [[(ix[e], False) for e in _pairs(set(range(v)) - set(S))] for S in itertools.combinations(range(v), k)]
    elif kind == "match":        # matching with k edges
        T = []
        for M in itertools.combinations(E, k):
            if len({x for e in M for x in e}) == 2 * k:
                T.append([(ix[e], True) for e in M])
    elif kind == "isolated":     # some vertex of degree 0
        T = [[(ix[tuple(sorted((a, b)))], False) for b in range(v) if b != a] for a in range(v)]
    elif kind == "deg":          # some vertex of degree >= k
        T = [[(ix[tuple(sorted((a, b)))], True) for b in N] for a in range(v)
             for N in itertools.combinations([b for b in range(v) if b != a], k)]
    elif kind == "maxdeg":       # every vertex degree <= k: some edge set whose complement ... (as DNF: no k+1 star)
        return None
    elif kind == "hamcycle":
        for p in itertools.permutations(range(1, v)):
            if p[0] < p[-1]:
                c = (0,) + p
                T.append([(ix[tuple(sorted((c[i], c[(i + 1) % v])))], True) for i in range(v)])
    elif kind == "hampath":
        for p in itertools.permutations(range(v)):
            if p[0] < p[-1]:
                T.append([(ix[tuple(sorted((p[i], p[i + 1])))], True) for i in range(v - 1)])
    elif kind == "conn":         # connected: some spanning tree (Pruefer sequences)
        for s in itertools.product(range(v), repeat=v - 2):
            deg = [1] * v
            for x in s:
                deg[x] += 1
            es = []
            for x in s:
                leaf = min(i for i in range(v) if deg[i] == 1)
                es.append(tuple(sorted((leaf, x)))); deg[leaf] -= 1; deg[x] -= 1
            u = [i for i in range(v) if deg[i] == 1]
            es.append(tuple(u))
            T.append([(ix[e], True) for e in es])
    else:
        return None
    return v, _minimal(T)


NAMES = (["col_v%d_2" % v for v in (5, 6, 7)] + ["col_v%d_3" % v for v in (5, 6, 7)] +
         ["indep_v5_3", "indep_v6_3", "indep_v6_4", "indep_v7_3", "indep_v7_4", "indep_v7_5"] +
         ["clique_v5_3", "clique_v6_3", "clique_v6_4", "clique_v7_3", "clique_v7_4"] +
         ["cover_v5_2", "cover_v5_3", "cover_v6_2", "cover_v6_3", "cover_v6_4", "cover_v7_2", "cover_v7_3", "cover_v7_4", "cover_v7_5"] +
         ["match_v5_2", "match_v6_2", "match_v6_3", "match_v7_2", "match_v7_3"] +
         ["isolated_v5", "isolated_v6", "isolated_v7", "deg_v5_3", "deg_v6_3", "deg_v6_4", "deg_v7_3", "deg_v7_4",
          "hamcycle_v5", "hamcycle_v6", "hampath_v5", "hampath_v6", "conn_v5", "conn_v6"])


def body(terms):
    return " || ".join("(" + " && ".join(("x %d" if p else "!(x %d)") % i for i, p in t) + ")" for t in terms)


def stmt(name, B):
    v, terms = dnf(name); n = v * (v - 1) // 2
    return "PEqualNP.MetaComplexity.HasCircuitSize %d (fun x : Fin %d → Bool => %s) %d" % (n, n, body(terms), B)


def stage(name, secs, procs=2):
    st = stmt(name, 10 ** 6); p = gp.parse(st); n = p["n"]
    g, o, how, T = gp.best_circuit(n, p["ast"], 10 ** 6)
    start = len(g)
    if secs > 0:
        g2, o2 = gp.resyn(n, g, o, 0, secs, procs)
        g2, o2 = gp._prune(n, g2, o2)
        if gp.ctable(n, g2, o2) == T and len(g2) < len(g):
            g, o = g2, o2
    d = tempfile.mkdtemp(prefix="gpst_"); cj = os.path.join(d, "c.json")
    json.dump({"gates": g, "out": o}, open(cj, "w"))
    print(name, "n", n, "terms", len(dnf(name)[1]), "start", start, how, "best", len(g), flush=True)
    gp.add(cj, n, name)


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[0] == "list":
        for nm in NAMES:
            v, t = dnf(nm); print(nm, "terms", len(t), "chars", len(body(t)))
    elif a[0] == "stmt":
        print(stmt(a[1], int(a[2])))
    elif a[0] == "stage":
        stage(a[1], float(a[2]), int(a[3]) if len(a) > 3 else 2)
