"""graphprop: HasCircuitSize n (fun x : Fin n → Bool => F) B where F is a formula in x i, !, &&, || (the maker's
graph-property ladders: edges of a 5-7 vertex graph in lex order, F = DNF of the property, e.g. bipartite, independent
set, matching). Truth table by brute force (numpy over 2^n rows); circuit from
  1. lib.json (best known circuits keyed by n and the table's sha1; the complement costs one extra NOT),
  2. structural builds of F (direct with shared ANDs, or one NOT over a shared-OR CNF when every literal is negated),
  3. SAT window resynthesis (winopt2, from Research's team/c15/win) when 1-2 miss the bound and time is given.
Proof file: packed truth-table layout of the merged L-meta-18870 proof (Apache-2.0), see tmpl.lean.

CLI:  gp.py STMT_FILE ID OUT.lean [secs]   exit 0 written, 3 bound missed, 4 other shape
      gp.py --add CIRCUIT.json N NAME       add a circuit to lib.json if it beats the stored one
      gp.py --lib                            list lib.json"""
import hashlib, json, os, re, sys, time, tempfile, subprocess
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
LIB = os.path.join(HERE, "lib.json")
MAXN = 21
R = re.compile(r"^\(?PEqualNP\.MetaComplexity\.HasCircuitSize (\d+) \(fun x : Fin (\d+) → Bool => (.*)\) (\d+)\)?$", re.S)
TOK = re.compile(r"\s*(x \d+|!|&&|\|\||\(|\))")


def tokens(src):
    out, i = [], 0
    src = src.strip()
    while i < len(src):
        m = TOK.match(src, i)
        if not m:
            return None
        out.append(m.group(1)); i = m.end()
        while i < len(src) and src[i] == " ":
            i += 1
    return out


def ast(tk):
    """('v', i) | ('not', a) | ('and', [..]) | ('or', [..]); None on a parse error"""
    pos = [0]

    def peek():
        return tk[pos[0]] if pos[0] < len(tk) else None

    def eat(t):
        if peek() != t:
            raise ValueError(t)
        pos[0] += 1

    def orx():
        xs = [andx()]
        while peek() == "||":
            pos[0] += 1; xs.append(andx())
        return xs[0] if len(xs) == 1 else ("or", xs)

    def andx():
        xs = [un()]
        while peek() == "&&":
            pos[0] += 1; xs.append(un())
        return xs[0] if len(xs) == 1 else ("and", xs)

    def un():
        if peek() == "!":
            pos[0] += 1; return ("not", un())
        if peek() == "(":
            pos[0] += 1; e = orx(); eat(")"); return e
        t = peek()
        if t and t.startswith("x "):
            pos[0] += 1; return ("v", int(t[2:]))
        raise ValueError(t)
    try:
        e = orx()
    except (ValueError, IndexError):
        return None
    return e if pos[0] == len(tk) else None


def parse(st):
    st = (st or "").strip()
    if st.startswith("¬"):
        return None
    m = R.match(st)
    if not m or m.group(1) != m.group(2):
        return None
    n, body, B = int(m.group(1)), m.group(3), int(m.group(4))
    if not 2 <= n <= MAXN:
        return None
    tk = tokens(body)
    if not tk:
        return None
    e = ast(tk)
    if e is None or max(_vars(e)) >= n:
        return None
    return {"n": n, "body": body.strip(), "B": B, "tokens": tk, "ast": e}


def _vars(e):
    if e[0] == "v":
        return {e[1]}
    if e[0] == "not":
        return _vars(e[1])
    s = set()
    for a in e[1]:
        s |= _vars(a)
    return s


# ---------- truth tables (python ints: bit r = value on row r, x i = bit i of r) ----------
_COLS = {}


def cols(n):
    if n not in _COLS:
        r = np.arange(1 << n, dtype=np.int64)
        _COLS[n] = [int.from_bytes(np.packbits(((r >> i) & 1).astype(np.uint8), bitorder="little").tobytes(), "little")
                    for i in range(n)]
    return _COLS[n]


def ftable(n, e):
    C = cols(n); full = (1 << (1 << n)) - 1

    def ev(e):
        if e[0] == "v":
            return C[e[1]]
        if e[0] == "not":
            return full ^ ev(e[1])
        xs = [ev(a) for a in e[1]]
        acc = xs[0]
        for x in xs[1:]:
            acc = acc & x if e[0] == "and" else acc | x
        return acc
    return ev(e)


def ctable(n, gates, out):
    W = list(cols(n)); full = (1 << (1 << n)) - 1
    for op, a, b in gates:
        W.append(W[a] & W[b] if op == 0 else (W[a] | W[b] if op == 1 else full ^ W[a]))
    return W[out]


def tabkey(n, T):
    return "%d:%s" % (n, hashlib.sha1(T.to_bytes(((1 << n) + 7) // 8, "little")).hexdigest())


# ---------- structural builds ----------
class B:
    def __init__(self, n):
        self.n = n; self.g = []; self.h = {}

    def op(self, o, a, b=None):
        if o == 2:
            k = (2, a)
        else:
            if a == b:
                return a
            k = (o, min(a, b), max(a, b))
        if k not in self.h:
            self.g.append([o, k[1], k[2] if o != 2 else k[1]]); self.h[k] = self.n + len(self.g) - 1
        return self.h[k]


def _share(b, o, sets):
    """Paar greedy: repeatedly build the pair of signals common to most sets; returns one signal per set"""
    sets = [list(dict.fromkeys(s)) for s in sets]
    while True:
        cnt = {}
        for s in sets:
            for i in range(len(s)):
                for j in range(i + 1, len(s)):
                    k = (min(s[i], s[j]), max(s[i], s[j])); cnt[k] = cnt.get(k, 0) + 1
        if not cnt:
            break
        (p, q), c = max(cnt.items(), key=lambda kv: (kv[1], -kv[0][0], -kv[0][1]))
        if c < 2:
            break
        w = b.op(o, p, q)
        for s in sets:
            if p in s and q in s:
                s.remove(p); s.remove(q); s.append(w)
    res = []
    for s in sets:
        acc = s[0]
        for x in s[1:]:
            acc = b.op(o, acc, x)
        res.append(acc)
    return res


def _dnf(e):
    """list of terms (list of (var, positive)) if e is an OR of ANDs of literals, else None"""
    def lit(a):
        if a[0] == "v":
            return (a[1], True)
        if a[0] == "not" and a[1][0] == "v":
            return (a[1][1], False)
        return None
    terms = e[1] if e[0] == "or" else [e]
    out = []
    for t in terms:
        ls = t[1] if t[0] == "and" else [t]
        ll = [lit(a) for a in ls]
        if any(x is None for x in ll):
            return None
        out.append(ll)
    return out


def _chain(b, o, xs):
    acc = xs[0]
    for x in xs[1:]:
        acc = b.op(o, acc, x)
    return acc


def builds(n, e):
    """candidate circuits (gates, out) from the formula's structure"""
    res = []
    d = _dnf(e)
    if d is not None:
        # direct: NOT per negated variable, shared ANDs, OR chain
        b = B(n); neg = {}
        sig = lambda v, p: v if p else neg.setdefault(v, b.op(2, v))
        tl = _share(b, 0, [[sig(v, p) for v, p in t] for t in d])
        res.append((b.g, _chain(b, 1, tl)))
        if all(not p for t in d for v, p in t):
            # one NOT: f = !(AND_t OR_{v in t} x v)
            for order in (0, 1):
                b = B(n)
                cl = _share(b, 1, [[v for v, p in t] for t in d])
                if order:
                    cl = _share(b, 0, [cl])
                    res.append((b.g + [[2, cl[0], cl[0]]], n + len(b.g)))
                else:
                    a = _chain(b, 0, cl); b.op(2, a); res.append((b.g, n + len(b.g) - 1))
        if all(p for t in d for v, p in t):
            b = B(n)
            tl = _share(b, 0, [[v for v, p in t] for t in d])
            res.append((b.g, _share(b, 1, [tl])[0]))
    # generic: hash-consed tree of the formula
    b = B(n)

    def go(x):
        if x[0] == "v":
            return x[1]
        if x[0] == "not":
            return b.op(2, go(x[1]))
        return _chain(b, 0 if x[0] == "and" else 1, [go(a) for a in x[1]])
    o = go(e)
    if o < n:
        b.g.append([0, o, o]); o = n
    res.append((b.g, o))
    return res


def _prune(n, gates, out):
    """drop gates the output does not use, renumber"""
    need = set(); st = [out]
    while st:
        w = st.pop()
        if w >= n and w not in need:
            need.add(w); op, a, c = gates[w - n]; st += [a] + ([c] if op != 2 else [])
    keep = sorted(need); ren = {w: n + i for i, w in enumerate(keep)}
    f = lambda w: ren.get(w, w)
    return [[gates[w - n][0], f(gates[w - n][1]), f(gates[w - n][2])] for w in keep], f(out)


# ---------- library ----------
def lib():
    try:
        return json.load(open(LIB))
    except Exception:
        return {}


def dual(n, T):
    """table of the dual f^d(x) = !f(!x): reversed rows, complemented"""
    N = 1 << n
    b = np.unpackbits(np.frombuffer(T.to_bytes((N + 7) // 8, "little"), dtype=np.uint8), bitorder="little")[:N][::-1]
    R = int.from_bytes(np.packbits(b, bitorder="little").tobytes(), "little")
    return ((1 << N) - 1) ^ R


def lookup_in(L, n, T):
    """smallest stored circuit for T: as stored, complemented (+1 NOT), or the dual of a stored circuit (AND and OR
    swapped computes f^d, De Morgan), complemented or not"""
    full = (1 << (1 << n)) - 1; D = dual(n, T); best = None
    for t, extra, swap in ((T, 0, 0), (full ^ T, 1, 0), (D, 0, 1), (full ^ D, 1, 1)):
        x = L.get(tabkey(n, t))
        if x and (best is None or len(x["gates"]) + extra < len(best[0])):
            g = [[(1 - op if op < 2 and swap else op), a, b] for op, a, b in x["gates"]]; o = x["out"]
            if extra:
                g = g + [[2, o, o]]; o = n + len(g) - 1
            best = (g, o, x.get("name", "") + (" dual" if swap else "") + (" +NOT" if extra else ""))
    return best


def lookup(n, T):
    return lookup_in(lib(), n, T)


def add(path, n, name):
    d = json.load(open(path)); g = [list(x) for x in d["gates"]]; o = d["out"]
    g, o = _prune(n, g, o)
    T = ctable(n, g, o); k = tabkey(n, T); L = lib()
    old = L.get(k)
    if old and len(old["gates"]) <= len(g):
        print("kept", k, len(old["gates"]), "<=", len(g)); return False
    L[k] = {"name": name, "gates": g, "out": o, "t": time.strftime("%Y-%m-%dT%H:%MZ", time.gmtime())}
    tmp = LIB + ".tmp"
    with open(tmp, "w") as f:
        json.dump(L, f, sort_keys=True, separators=(",", ":"))
    os.replace(tmp, LIB)
    print("added", name, k, len(g))
    _glib_put(n, T, name, g, o)
    return True


GLIB = "/mnt/project-files/team/w12/glib"     # w12's cloud library (same sha1 of the table bytes, first 20 hex)


def _glib_put(n, T, name, g, o):
    if not os.path.isdir(GLIB):
        return
    f = os.path.join(GLIB, "%d_%s.json" % (n, tabkey(n, T).split(":")[1][:20]))
    try:
        old = json.load(open(f))
        if len(old["gates"]) <= len(g):
            return
    except Exception:
        pass
    with open(f + ".tmp", "w") as fh:
        json.dump({"n": n, "name": "gp " + name, "gates": g, "out": o}, fh)
    os.replace(f + ".tmp", f)


def sync():
    """import w12's glib into lib.json (better circuits only)"""
    for fn in sorted(os.listdir(GLIB)):
        if not fn.endswith(".json"):
            continue
        try:
            d = json.load(open(os.path.join(GLIB, fn)))
        except Exception:
            continue
        tmp = tempfile.mkdtemp(prefix="gpsync_"); cj = os.path.join(tmp, "c.json")
        json.dump({"gates": d["gates"], "out": d["out"]}, open(cj, "w"))
        nm = d.get("name", fn)
        if not nm.startswith("gp "):
            add(cj, d["n"], "glib " + nm)


# ---------- resynthesis ----------
def resyn(n, gates, out, B, secs, procs=4):
    """winopt2 in `procs` processes (seeds 1..procs) for secs; returns the best (gates, out)"""
    d = tempfile.mkdtemp(prefix="gpres_"); cj = os.path.join(d, "c.json")
    json.dump({"gates": gates, "out": out}, open(cj, "w"))
    ps = [subprocess.Popen([sys.executable, os.path.join(HERE, "winrun.py"), cj, str(n), str(secs), str(s), "9", "1",
                            str(B)], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL) for s in range(1, procs + 1)]
    t0 = time.time()
    best = (gates, out)
    while any(p.poll() is None for p in ps):
        time.sleep(1)
        for s in range(1, procs + 1):
            f = os.path.join(d, "c.best%d.json" % s)
            try:
                x = json.load(open(f))
            except Exception:
                continue
            if len(x["gates"]) < len(best[0]):
                best = (x["gates"], x["out"])
        if len(best[0]) <= B:
            break
        if time.time() - t0 > secs + 30:
            break
    for p in ps:
        if p.poll() is None:
            p.kill()
    return best


def best_circuit(n, e, B, secs=0):
    T = ftable(n, e)
    cands = []
    lk = lookup(n, T)
    if lk:
        cands.append((lk[0], lk[1], "lib " + lk[2]))
    for g, o in builds(n, e):
        g, o = _prune(n, g, o); cands.append((g, o, "build"))
    cands = [c for c in cands if ctable(n, c[0], c[1]) == T]
    cands.sort(key=lambda c: len(c[0]))
    g, o, how = cands[0]
    if len(g) > B and secs > 0:
        g2, o2 = resyn(n, g, o, B, secs)
        g2, o2 = _prune(n, g2, o2)
        if ctable(n, g2, o2) == T and len(g2) < len(g):
            g, o, how = g2, o2, "resyn"
    return g, o, how, T


# ---------- Lean ----------
def _wit(gates, out):
    nm = {0: ".and", 1: ".or", 2: ".not"}
    gs = ", ".join("⟨%s, [%s]⟩" % (nm[op], str(a) if op == 2 else "%d, %d" % (a, b)) for op, a, b in gates)
    return "⟨[%s], %d⟩" % (gs, out)


def _expected(tk):
    m = {"!": "~~~", "&&": "&&&", "||": "|||", "(": "(", ")": ")"}
    out = []
    for i, t in enumerate(tk):
        if t.startswith("x "):
            bare = 0 < i < len(tk) - 1 and tk[i - 1] == "(" and tk[i + 1] == ")"
            out.append(("source %s" if bare else "(source %s)") % t[2:])
        else:
            out.append(m[t])
    s = ""
    for t in out:
        if t in ("&&&", "|||"):
            s += " " + t + " "
        else:
            s += t
    return s


def emit(gid, st, p, gates, out):
    mod = gid.replace("-", "_"); n = p["n"]
    t = open(os.path.join(HERE, "tmpl.lean")).read()
    for k, v in (("@WITNESS@", _wit(gates, out)), ("@EXPECTED@", _expected(p["tokens"])), ("@TARGET@", p["body"]),
                 ("@STMT@", st.strip()), ("@MOD@", mod), ("@N@", str(1 << n)), ("@n@", str(n)), ("@B@", str(p["B"]))):
        t = t.replace(k, v)
    return t


def solve(gid, st, outp, secs=0):
    p = parse(st)
    if p is None:
        print("other shape"); return 4
    g, o, how, T = best_circuit(p["n"], p["ast"], p["B"], secs)
    print(gid, "n", p["n"], "bound", p["B"], "gates", len(g), how)
    if len(g) > p["B"]:
        return 3
    with open(outp, "w") as f:
        f.write(emit(gid, st, p, g, o))
    return 0


if __name__ == "__main__":
    a = sys.argv[1:]
    if a and a[0] == "--add":
        sys.exit(0 if add(a[1], int(a[2]), a[3]) else 1)
    if a and a[0] == "--sync":
        sync(); sys.exit(0)
    if a and a[0] == "--lib":
        for k, v in sorted(lib().items(), key=lambda kv: kv[1].get("name", "")):
            print(k[:14], len(v["gates"]), v.get("name", ""))
        sys.exit(0)
    st = open(a[0]).read()
    sys.exit(solve(a[1], st, a[2], float(a[3]) if len(a) > 3 else 0))
