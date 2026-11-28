"""store: one local store of FINISHED Lean files, keyed by a hash of the normalized posted statement (desk steps) or
template (value steps). At posting a hit is a lookup plus a module rename: no SAT, no search, no background job.

Layout (WATCH_STORE, default $WATCH_HOME/store): <key>.lean.xz (module written as the placeholder) + <key>.json
{"kind": "value"|"step", "K": K (value steps), "src": where it came from,
"check": "checked"|"failed" (absent = pending), "csecs": compile seconds} (CACHE CHECK: watch/storecheck.py).
Placeholders: value steps V_meta_999999__k<K>, desk steps L_meta_999999 (module and namespace).
Fed by: sync() from the toolkit's cache/ folders (cache/v4circ, cache/v4lit: data merged from cache branches) and
put_file() after every PR we open (a reposted statement is then a lookup)."""
import os, re, json, hashlib, lzma, time, shutil

TK = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HOME = os.environ.get("WATCH_HOME", os.path.expanduser("~/pnp-desk/watch"))
STORE = os.environ.get("WATCH_STORE", os.path.join(HOME, "store"))
VPH, LPH = "V_meta_999999__k", "L_meta_999999"
# value-step templates exactly as the desk posts them (T swapped in): cache entries are filed under these
VT = {"circ": "PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => ({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) @@VALUE@@ ∧\n  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 4 (fun x : Fin 4 → Bool => ({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → @@VALUE@@ ≤ t",
      "lit": "PEqualNP.Represents.HasLitSize 4 (fun x : Fin 4 → Bool => ({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) @@VALUE@@ ∧\n  ∀ t : ℕ, PEqualNP.Represents.HasLitSize 4 (fun x : Fin 4 → Bool => ({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → @@VALUE@@ ≤ t"}


def key_of_text(kind, text):
    return hashlib.sha256((kind + "\0" + " ".join(text.split())).encode()).hexdigest()[:32]


# Six-input monotone table steps ("Table 2"): the desk re-words titles and the table numeral (T, A * 2 ^ 32 + B) from
# wave to wave, so these are keyed by the 64-bit table value under the one statement shape: any spelling hits.
_F6 = r"Nat\.testBit \(([0-9 *+^]+)\) \(∑ i : Fin 6, if x i then 2 \^ \(i : ℕ\) else 0\)"
_R6 = re.compile(r"^∀ s : ℕ, PEqualNP\.MetaComplexity\.HasCircuitSize 6 \(fun x : Fin 6 → Bool => " + _F6 +
                 r"\) s → ∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.Monotone2 C ∧ "
                 r"C\.size ≤ s ∧ ∀ x : Fin 6 → Bool, C\.eval \(List\.ofFn x\) = " + _F6 + r"$", re.S)


def _num(e):
    e = " ".join(e.split())
    if not re.fullmatch(r"[0-9 *+^]+", e) or len(e) > 80:
        return None
    try:
        return eval(e.replace("^", "**"), {"__builtins__": {}})
    except Exception:
        return None


def six(stmt):
    """(T, numeral text) for a positive six-input table statement, else None."""
    m = _R6.match(" ".join((stmt or "").split()))
    if not m or " ".join(m.group(1).split()) != " ".join(m.group(2).split()):
        return None
    T = _num(m.group(1))
    return (T, " ".join(m.group(1).split())) if T is not None and 0 <= T < 1 << 64 else None


def key(g):
    if g.get("kind") == "value":
        return key_of_text("value", g.get("template") or "")
    t = six(g.get("statement"))
    if t:
        return key_of_text("six", str(t[0]))
    return key_of_text("step", g.get("statement") or "")


def _keys(g):
    """Lookup order: the key (canonical for six-input tables), then the exact-text key (entries filed before)."""
    k = key(g); e = key_of_text("step", g.get("statement") or "") if g.get("kind") != "value" else k
    return [k] if e == k else [k, e]


def _respell(txt, g):
    """A six-input hit filed under another spelling of the same table: put the posted numeral in its place."""
    t = six(g.get("statement"))
    if not t:
        return txt
    for e in set(" ".join(x.split()) for x in re.findall(r"Nat\.testBit \(([0-9 *+^]+)\)", txt)):
        if e != t[1] and _num(e) == t[0]:
            txt = txt.replace(f"Nat.testBit ({e})", f"Nat.testBit ({t[1]})")
    return txt


def _mod(g, K=None):
    gid = g["id"]
    if g.get("kind") == "value":
        return f"V_{gid.replace('L-', '').replace('-', '_')}__k{K}"
    return gid.replace("-", "_")


def meta(g):
    for k in _keys(g):
        try:
            return json.load(open(os.path.join(STORE, k + ".json")))
        except Exception:
            pass
    return None


# Six-input timing gate (orchestrator 2026-11-26, measured on one core: CI timeouts 1421-1900 s, merged files
# 389-531 s): a six-input entry whose CI time is over SIX_CI_MAX seconds does not fire. The CI time is the entry's
# measured json field ci_s (local store or the toolkit's cache/store copy, the larger wins). Unmeasured entries
# always fire; their prediction, atlas rows (sum of the file's ...N match table) x 0.3 s + 25 s, is a logged hint.
SIX_CI_MAX = float(os.environ.get("SIX_CI_MAX", "900"))
_RN = re.compile(r"^def \S+N \(k : Nat\) : Nat :=\n  match k with\n((?:  \| \d+ => \d+\n)*)  \| _ => 0", re.M)
_EST = {}
CSTORE = os.path.join(TK, "cache", "store")


def rows_of(txt):
    """Atlas rows of a six-input file: the sum over every level table `def <X>N (k : Nat) : Nat := match k with ...`."""
    return sum(int(x) for b in _RN.findall(txt) for x in re.findall(r"=> (\d+)", b))


PATCHED = "def eqF (a b : Sig) : Bool := Nat.beq"     # the faster model (patch6 / patch6b, table/sixinput 4568a65d)


def est_of(txt):
    """predicted CI seconds of a six-input file: faster model 35 s + 0.06 s per row (Research 10:40: 16687 947 -> 392 s)
    times a 1.5 safety factor until w6's 10-file sample reports (w5 10:42: a 260 KB gen6p file took 625 s, 1.7x the
    estimate), old model 25 s + 0.3 s per row"""
    r = rows_of(txt)
    return round(SIX_SAFETY * (35 + 0.06 * r), 1) if PATCHED in txt else round(25 + 0.3 * r, 1)


SIX_SAFETY = float(os.environ.get("SIX_SAFETY", "1.5"))


def _timeout_only(m):
    """a local failure that is only a CI timeout on the old slow file (csecs >= 1200 or a timeout reason)"""
    return m.get("check") == "failed" and (float(m.get("csecs") or 0) >= 1200 or
                                           "timeout" in str(m.get("reason", "")).lower())


def ci_est(g):
    """(seconds, "measured"|"predicted") for a six-input store entry of step g, else None."""
    if not six(g.get("statement")):
        return None
    for k in _keys(g):
        ms = []
        for d in (STORE, CSTORE):
            try:
                ms.append(json.load(open(os.path.join(d, k + ".json"))))
            except Exception:
                pass
        if not ms:
            continue
        # only real measurements gate: a ci_s that is an estimate (ci_src "w6 estimate ...") does not count
        cs = [m["ci_s"] for m in ms if isinstance(m.get("ci_s"), (int, float))
              and not str(m.get("ci_src") or "").startswith("w6 estimate")]
        if cs:
            return float(max(cs)), "measured"
        if k not in _EST:
            try:
                txt = lzma.decompress(open(os.path.join(STORE, k + ".lean.xz"), "rb").read()).decode()
            except Exception:
                try:
                    txt = lzma.decompress(open(os.path.join(CSTORE, k + ".lean.xz"), "rb").read()).decode()
                except Exception:
                    return None
            _EST[k] = est_of(txt)
        return _EST[k], "predicted"
    return None


_GATED = set()


def six_slow(g):
    """True if g is a six-input entry whose MEASURED ci_s is over the gate (logged once per step to watch.log)."""
    e = ci_est(g)
    if e and e[1] == "predicted" and e[0] > SIX_CI_MAX and ("hint", g.get("id")) not in _GATED:
        _GATED.add(("hint", g.get("id")))      # unmeasured entries always fire: the prediction is a logged hint only
        try:
            with open(os.path.join(HOME, "watch.log"), "a") as f:
                f.write(time.strftime("%Y-%m-%d %H:%M:%S ") + f"STORE-SLOW-HINT {g.get('id')} predicted {e[0]:.0f} s "
                        f"> {SIX_CI_MAX:.0f} s: unmeasured, fired anyway\n")
        except OSError:
            pass
    if not e or e[1] != "measured" or e[0] <= SIX_CI_MAX:
        return False
    if g.get("id") not in _GATED:
        _GATED.add(g.get("id"))
        try:
            with open(os.path.join(HOME, "watch.log"), "a") as f:
                f.write(time.strftime("%Y-%m-%d %H:%M:%S ") + f"STORE-SLOW {g.get('id')} {e[1]} {e[0]:.0f} s "
                        f"> {SIX_CI_MAX:.0f} s: store hit not fired\n")
        except OSError:
            pass
    return True


def selftest():
    """Timing gate on a scratch store: measured over/under the gate, toolkit ci_s winning, predicted from rows."""
    import tempfile
    global STORE, CSTORE, HOME
    old = STORE, CSTORE, HOME
    with tempfile.TemporaryDirectory() as d:
        STORE, CSTORE, HOME = os.path.join(d, "s"), os.path.join(d, "c"), d
        os.makedirs(STORE); os.makedirs(CSTORE)
        f6 = "Nat.testBit ({T}) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)"
        st = ("∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => " + f6 + ") s → ∃ C : "
              "PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ "
              "∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = " + f6)
        def lean(rows):
            body = "".join(f"  | {i} => {n}\n" for i, n in enumerate(rows))
            return f"def XN (k : Nat) : Nat :=\n  match k with\n{body}  | _ => 0\ntheorem {LPH} : True := trivial\n"
        cases = [("A", 7, {"ci_s": 1421}, [10], False), ("B", 8, {"ci_s": 531}, [10], True),
                 ("C", 9, {}, [1000, 500], True),        # 1500 rows: 475 s predicted
                 ("D", 10, {}, [3000, 1000], True),      # 4000 rows: 1225 s predicted, unmeasured: fires
                 ("E", 11, {"ci_s": 400}, [10], False)]  # toolkit copy measured 1900 s: the larger wins
        for gid, T, m, rows, want in cases:
            g = {"id": gid, "statement": st.format(T=T)}
            _put(key(g), lean(rows), {"kind": "step", "src": "selftest", **m})
            if gid == "E":
                with open(os.path.join(CSTORE, key(g) + ".json"), "w") as f:
                    json.dump({"kind": "step", "ci_s": 1900}, f)
            got = bool(meta(g)) and not six_slow(g)
            assert got == want, (gid, ci_est(g), got)
        gF = {"id": "F", "statement": st.format(T=12)}             # an estimated ci_s (ci_src "w6 estimate") never gates
        _put(key(gF), lean([10]), {"kind": "step", "src": "selftest", "ci_s": 9999, "ci_src": "w6 estimate 200+0.06*rows"})
        assert not six_slow(gF) and ci_est(gF)[1] == "predicted", ci_est(gF)
        assert not six_slow({"id": "N", "statement": "True"})      # not six-input: never gated
        # w6 10:35: a toolkit cache/store entry with a new "patch" replaces the synced copy; same patch or a
        # locally failed copy stays; a toolkit check=failed still revokes
        global TK
        otk = TK; TK = os.path.join(d, "tk"); cs = os.path.join(TK, "cache", "store"); os.makedirs(cs)
        def put(dirn, k, txt, meta_):
            with open(os.path.join(dirn, k + ".lean.xz"), "wb") as f:
                f.write(lzma.compress(txt.encode()))
            with open(os.path.join(dirn, k + ".json"), "w") as f:
                json.dump(meta_, f)
        def txt_of(k):
            return lzma.decompress(open(os.path.join(STORE, k + ".lean.xz"), "rb").read()).decode()
        put(STORE, "pA", "old A", {"kind": "x"}); put(cs, "pA", "new A", {"kind": "x", "patch": "patch6"})
        put(STORE, "pB", "old B", {"kind": "x", "patch": "patch6"}); put(cs, "pB", "new B", {"kind": "x", "patch": "patch6"})
        put(STORE, "pC", "old C", {"kind": "x", "check": "failed"}); put(cs, "pC", "new C", {"kind": "x", "patch": "patch6"})
        put(STORE, "pD", "old D", {"kind": "x"}); put(cs, "pD", "new D", {"kind": "x", "check": "failed"})
        put(STORE, "pE", "old E", {"kind": "x", "check": "failed", "csecs": 2411})
        put(cs, "pE", "new E", {"kind": "x", "patch": "patch6", "check": "checked", "csecs": 128})
        sync(force=True)
        assert txt_of("pA") == "new A" and json.load(open(os.path.join(STORE, "pA.json")))["patch"] == "patch6"
        assert txt_of("pB") == "old B" and txt_of("pC") == "old C"
        assert json.load(open(os.path.join(STORE, "pD.json"))).get("check") == "failed"
        assert not [f for f in os.listdir(STORE) if f.endswith(".tmp")]
        mE = json.load(open(os.path.join(STORE, "pE.json")))
        assert txt_of("pE") == "new E" and mE["check"] == "checked" and mE["csecs"] == 128, mE
        assert est_of("x") == 25 and est_of(PATCHED + "\n") == round(SIX_SAFETY * 35, 1)
        TK = otk
        assert abs(ci_est({"statement": st.format(T=9)})[0] - 475) < 1
    STORE, CSTORE, HOME = old
    return True


def has(g):
    """A usable entry: compile-checked, or not checked yet (pending is submitted at posting all the same: the
    background check, watch/storecheck.py, never delays a PR). An entry that failed its check is never used, nor a
    six-input entry over the timing gate (six_slow)."""
    sync()
    m = meta(g)
    return bool(m) and m.get("check") != "failed" and not six_slow(g)


def get(g, out_dir):
    """Write the stored file for step g into out_dir under its real module name; returns the path or None."""
    for k in _keys(g):
        try:
            meta = json.load(open(os.path.join(STORE, k + ".json")))
            txt = lzma.decompress(open(os.path.join(STORE, k + ".lean.xz"), "rb").read()).decode()
            break
        except Exception:
            continue
    else:
        return None
    txt = _respell(txt, g)
    K = meta.get("K")
    mod = _mod(g, K)
    txt = txt.replace(VPH + str(K), mod) if g.get("kind") == "value" else re.sub(rf"\b{LPH}\b", mod, txt)
    p = os.path.join(out_dir, mod + ".lean")
    with open(p, "w") as f:
        f.write(txt)
    return p


def _put(k, txt, meta):
    os.makedirs(STORE, exist_ok=True)
    with open(os.path.join(STORE, k + ".lean.xz.tmp"), "wb") as f:
        f.write(lzma.compress(txt.encode(), preset=6))
    os.replace(os.path.join(STORE, k + ".lean.xz.tmp"), os.path.join(STORE, k + ".lean.xz"))
    with open(os.path.join(STORE, k + ".json"), "w") as f:
        json.dump(meta, f)


def put_file(g, path, src="submitted"):
    """File a finished proof of step g (after we opened its PR) under its statement."""
    try:
        txt = open(path).read(); mod = os.path.basename(path)[:-5]
        if g.get("kind") == "value":
            m = re.fullmatch(r"V_meta_\d+__k(\d+)", mod)
            if not m:
                return
            K = int(m.group(1)); txt = txt.replace(mod, VPH + str(K)); meta = {"kind": "value", "K": K, "src": src}
        else:
            txt = re.sub(rf"\b{re.escape(mod)}\b", LPH, txt); meta = {"kind": "step", "src": src}
        _put(key(g), txt, meta)
    except Exception:
        pass


_SYNC = {"t": 0.0}


def _canon(k, upgrade=False):
    """An entry filed under exact text (older prestore runs) that is a six-input table: also file it under its
    canonical key, so a re-worded post still hits. upgrade: also replace a canonical copy with another "patch"."""
    try:
        m = json.load(open(os.path.join(STORE, k + ".json")))
        if m.get("kind") != "step":
            return
        txt = lzma.decompress(open(os.path.join(STORE, k + ".lean.xz"), "rb").read()).decode()
        h = re.search(rf"^theorem\s+\S*{LPH}\s*:(.*?):=", txt, re.M | re.S)
        c = key({"statement": h.group(1)}) if h else k
        cj = os.path.join(STORE, c + ".json")
        stale = upgrade and os.path.exists(cj) and json.load(open(cj)).get("patch") != m.get("patch") and \
            (json.load(open(cj)).get("check") != "failed" or _timeout_only(json.load(open(cj))))
        if c != k and (stale or not os.path.exists(cj)):
            shutil.copyfile(os.path.join(STORE, k + ".lean.xz"), os.path.join(STORE, c + ".lean.xz"))
            shutil.copyfile(os.path.join(STORE, k + ".json"), os.path.join(STORE, c + ".json"))
    except Exception:
        pass


def sync(force=False):
    """Merge the toolkit's cache/v4<kind>/ folders into the store (only sources whose index changed)."""
    if not force and time.time() - _SYNC["t"] < 60:
        return
    _SYNC["t"] = time.time()
    sp = os.path.join(STORE, "_synced.json")
    try:
        seen = json.load(open(sp))
    except Exception:
        seen = {}
    # cache/store/: entries already in the store layout (<key>.json + <key>.lean.xz), e.g. single files for steps
    # that are not posted right now (put there with `store.py add GAPS.json GID FILE cache/store`)
    cs = os.path.join(TK, "cache", "store")
    if os.path.isdir(cs):
        os.makedirs(STORE, exist_ok=True)
        for f in os.listdir(cs):
            if f.endswith(".json") and os.path.exists(os.path.join(STORE, f)):
                # a toolkit entry marked check=failed (e.g. w5 rootfix) revokes the local copy too
                try:
                    tj = json.load(open(os.path.join(cs, f))); lj = json.load(open(os.path.join(STORE, f)))
                    if tj.get("check") == "failed" and lj.get("check") != "failed":
                        shutil.copyfile(os.path.join(cs, f), os.path.join(STORE, f))
                    elif tj.get("patch") and tj.get("patch") != lj.get("patch") and tj.get("check") != "failed" \
                            and (lj.get("check") != "failed" or _timeout_only(lj)):
                        # (PC 10:40: 14 heavy entries failed only by timeout on the old file: the patch replaces them,
                        # and the toolkit json, with its own check fields, replaces the failed marker)
                        # w6 10:35: a toolkit "patch" upgrade (patch6: 4x faster compile) replaces the local copy;
                        # file first, json (the marker) last, each through a temp name, so a reader never sees half
                        for src, dst in ((f[:-5] + ".lean.xz",) * 2, (f, f)):
                            shutil.copyfile(os.path.join(cs, src), os.path.join(STORE, dst + ".tmp"))
                            os.replace(os.path.join(STORE, dst + ".tmp"), os.path.join(STORE, dst))
                        _canon(f[:-5], upgrade=True)
                except (OSError, ValueError):
                    pass
                continue
            if f.endswith(".json") and not os.path.exists(os.path.join(STORE, f)):
                try:
                    shutil.copyfile(os.path.join(cs, f[:-5] + ".lean.xz"), os.path.join(STORE, f[:-5] + ".lean.xz"))
                    shutil.copyfile(os.path.join(cs, f), os.path.join(STORE, f))
                    _canon(f[:-5])
                except OSError:
                    pass
    for kind in VT:
        d = os.path.join(TK, "cache", "v4" + kind)
        ip = os.path.join(d, "index.json")
        try:
            mt = str(os.path.getmtime(ip))
        except OSError:
            continue
        if seen.get(ip) == mt:
            continue
        os.makedirs(STORE, exist_ok=True)
        for name, e in json.load(open(ip)).items():
            K = e.get("K")
            if not K:
                continue
            T = int(name.split("_", 1)[1])
            k = key_of_text("value", VT[kind].format(T=T))
            mp = os.path.join(STORE, k + ".json")
            if os.path.exists(mp):                # carry a cloud check result over to the store entry
                if e.get("check"):
                    try:
                        m = json.load(open(mp))
                        if m.get("check") != e["check"] and m.get("src") == f"cache/v4{kind}":
                            m.update(check=e["check"], csecs=e.get("csecs"))
                            with open(mp, "w") as f:
                                json.dump(m, f)
                    except Exception:
                        pass
                continue
            try:                      # cache files are already xz of the placeholder text: copy as they are
                shutil.copyfile(os.path.join(d, f"{name}.lean.xz"), os.path.join(STORE, k + ".lean.xz"))
            except OSError:
                continue
            with open(os.path.join(STORE, k + ".json"), "w") as f:
                json.dump({"kind": "value", "K": K, "src": f"cache/v4{kind}",
                           **({"check": e["check"], "csecs": e.get("csecs")} if e.get("check") else {})}, f)
        seen[ip] = mt
        os.makedirs(STORE, exist_ok=True)
        with open(sp, "w") as f:
            json.dump(seen, f)


def predict(kind, stmt, path, out, src=None):
    """File a finished proof under a PREDICTED statement (step) or template (value step) that is not posted yet.
    kind: "step" (stmt = the desk's statement text) or "value" (stmt = the template with @@VALUE@@).
    The module name is read from the file name: L_<anything> for a step, V_<anything>__k<K> for a value step;
    every whole-word use of it (theorem, helper namespace) becomes the placeholder. Returns the key."""
    txt = open(path).read(); mod = os.path.basename(path)[:-5]
    if len(txt.encode()) > 524288:
        raise SystemExit(f"{path}: over 512 KB, CI refuses it")
    bad = [w for w in ("sorry", "native_decide", "admit") if re.search(rf"\b{w}\b", txt)] + (['"'] if '"' in txt else [])
    if bad or re.search(r"^\s*#", txt, re.M):
        raise SystemExit(f"{path}: refused ({bad or '# command'})")
    if not re.search(rf"\btheorem\s+(\S*\.)?{re.escape(mod)}\b", txt):
        raise SystemExit(f"{path}: no theorem named after the file ({mod})")
    if kind == "value":
        m = re.fullmatch(r"V_\w+__k(\d+)", mod)
        if not m or "@@VALUE@@" not in stmt:
            raise SystemExit(f"{path}: value needs file V_..._k<K>.lean and a template with @@VALUE@@")
        K = int(m.group(1)); txt = re.sub(rf"\b{re.escape(mod)}\b", VPH + str(K), txt); meta = {"kind": "value", "K": K}
    elif kind == "step":
        txt = re.sub(rf"\b{re.escape(mod)}\b", LPH, txt); meta = {"kind": "step"}
    else:
        raise SystemExit("kind must be step or value")
    meta["src"] = src or ("predicted " + os.path.basename(path))
    k = key({"kind": kind, "template": stmt} if kind == "value" else {"statement": stmt})
    global STORE
    old, STORE = STORE, out
    try:
        _put(k, txt, meta)
    finally:
        STORE = old
    return k


if __name__ == "__main__":
    import sys
    if len(sys.argv) >= 3 and sys.argv[1] == "predict":
        # store.py predict step|value STMT_FILE LEAN_FILE [DIR]     one proof
        # store.py predict LIST.tsv [DIR]                            many: lines "kind<TAB>stmt_file<TAB>lean_file"
        a = sys.argv[2:]
        if a[0] in ("step", "value"):
            jobs, out = [a[:3]], (a[3] if len(a) > 3 else os.path.join(TK, "cache", "store"))
        else:
            jobs = [l.rstrip("\n").split("\t") for l in open(a[0]) if l.strip()]
            out = a[1] if len(a) > 1 else os.path.join(TK, "cache", "store")
        for kind, sf, lf in jobs:
            print(predict(kind, open(sf).read(), lf, out), kind, os.path.basename(lf))
        sys.exit(0)
    if len(sys.argv) == 6 and sys.argv[1] == "add":      # store.py add GAPS.json GID FILE DIR: file a finished proof
        _, _, gp, gid, fp, out = sys.argv
        g = next(x for x in json.load(open(gp))["gaps"] if x["id"] == gid)
        STORE = out
        put_file(g, fp, "added " + os.path.basename(fp))
        print(key(g), os.listdir(out))
