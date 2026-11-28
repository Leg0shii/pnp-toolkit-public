"""emit128.py: proof files for the fixed 128 by 128 table steps (L-meta-19358/19371/19373 and later rungs)
  ∃ C : Circuit, FanInTwo C ∧ C.size ≤ B ∧ Represents (fun u v : Fin 128 => (([0x.., ...] : List ℕ).getD u.val 0).testBit v.val) C
Proof layout: upstream L_meta_19035 by Stasana (#25096, Apache-2.0), credited in the file (tmpl.lean).
Circuit input (JSON): {"gates": [["or", [a, b]], ["and", [a, b]], ["not", [a]], ...], "out": w}
  wires 0..127 = left (row u) inputs, 128..255 = right (column v) inputs, gate j = wire 256 + j.
Checks before writing: statement shape, AND/OR with two inputs and NOT with one (the proof's goodGate), wires read
earlier wires only, size <= B, right on all 16384 one-row-one-column inputs (bit-parallel), no double quote, <= 512 KiB.
  emit128.py GAPS.json ID CIRCUIT.json OUT.lean      exit 0 written, 3 bound missed or wrong circuit, 4 other shape
  emit128.py --self                                  regenerate L_meta_19035 from its own gates (byte check)"""
import json, os, re, sys

D = os.path.dirname(os.path.abspath(__file__))
TMPL = os.path.join(D, "tmpl.lean")
R = re.compile(r"^∃ C : PEqualNP\.CircuitLowerBounds\.Circuit, PEqualNP\.MetaComplexity\.FanInTwo C ∧ C\.size ≤ (\d+) ∧ "
               r"PEqualNP\.Represents\.Represents \(fun u v : Fin 128 => \(\(\[((?:0x[0-9a-f]+, )*0x[0-9a-f]+)\] : List ℕ\)"
               r"\.getD u\.val 0\)\.testBit v\.val\) C$")
N = 128
MAXB = 524288
CHUNK = 40


def parse(st):
    m = R.match(" ".join((st or "").split()))
    if not m:
        return None
    rows = m.group(2).split(", ")
    if len(rows) != N:
        return None
    return {"B": int(m.group(1)), "rows": rows, "vals": [int(x, 16) for x in rows]}


def check(vals, gates, out):
    """(ok, why): goodGate shapes, wire order, and the value on all 16384 promise inputs, bit-parallel over the packed
    table (bit 128*u + v), the same simulation as the proof"""
    full = (1 << (N * N)) - 1
    m128 = (1 << N) - 1
    col = sum(1 << (N * u) for u in range(N))
    w = [m128 << (N * i) for i in range(N)] + [col << j for j in range(N)]
    for j, g in enumerate(gates):
        op, ins = g
        if not ((op in ("and", "or") and len(ins) == 2) or (op == "not" and len(ins) == 1)):
            return False, f"gate {j}: {op} with {len(ins)} inputs (proof allows AND/OR of two, NOT of one)"
        if any(not (0 <= i < len(w)) for i in ins):
            return False, f"gate {j} reads a wire that does not exist yet"
        a = w[ins[0]]
        w.append(a & w[ins[1]] if op == "and" else a | w[ins[1]] if op == "or" else full ^ a)
    if not (0 <= out < len(w)):
        return False, "output wire does not exist"
    want = sum(v << (N * u) for u, v in enumerate(vals))
    return (w[out] == want), ("ok" if w[out] == want else "wrong on some promise input")


def emit(gid, st, p, gates, out):
    mod = gid.replace("-", "_")
    rows = "  [" + ",\n   ".join(p["rows"]) + "]"
    ch = [gates[i:i + CHUNK] for i in range(0, len(gates), CHUNK)] or [[]]
    parts = []
    for k, c in enumerate(ch):
        body = ",\n".join("  ⟨GateOp.%s, [%s]⟩" % (op, ", ".join(map(str, ins))) for op, ins in c)
        parts.append(f"def gates{k} : List Gate := [\n{body}\n]")
    cat = " ++\n".join(f"  gates{k}" for k in range(len(ch)))
    g = "\n\n".join(parts) + f"\n\ndef cktGates : List Gate :=\n{cat}\n\ndef ckt : Circuit := ⟨cktGates, {out}⟩\n"
    t = open(TMPL).read()
    return (t.replace("@ROWS@", rows).replace("@GATES@\n", g).replace("@OUT@", str(out)).replace("@B@", str(p["B"]))
             .replace("@STMT@", " ".join(st.split())).replace("@MOD@", mod))


def make(gid, st, circ, outp):
    p = parse(st)
    if not p:
        print("emit128: other shape", gid); return 4
    gates, o = [[x[0], list(x[1])] for x in circ["gates"]], int(circ["out"])
    if len(gates) > p["B"]:
        print("emit128:", gid, "bound", p["B"], "gates", len(gates), ": over the bound"); return 3
    ok, why = check(p["vals"], gates, o)
    if not ok:
        print("emit128:", gid, why); return 3
    txt = emit(gid, st, p, gates, o)
    if '"' in txt or len(txt.encode()) > MAXB:
        print("emit128:", gid, "guard: double quote or over 512 KiB", len(txt.encode())); return 3
    open(outp, "w").write(txt)
    print("emit128:", gid, "bound", p["B"], "gates", len(gates), "bytes", len(txt.encode())); return 0


GATE = re.compile(r"⟨GateOp\.(and|or|not), \[([\d, ]*)\]⟩")


def from_lean(txt):
    """the gate list and output wire of a file in this layout"""
    gs = [[op, [int(x) for x in ins.split(", ") if x]] for op, ins in GATE.findall(txt)]
    o = int(re.search(r"def ckt : Circuit := ⟨cktGates, (\d+)⟩", txt).group(1))
    return {"gates": gs, "out": o}


if __name__ == "__main__":
    a = sys.argv[1:]
    if a and a[0] == "--self":
        ref = open(a[1] if len(a) > 1 else os.path.join(D, "ref19035.lean")).read()
        st = re.search(r"^theorem PEqualNP\.Outside\.L_meta_19035 : (.*) :=$", ref, re.M).group(1)
        c = from_lean(ref); p = parse(st)
        assert p and check(p["vals"], c["gates"], c["out"])[0], "19035 circuit check"
        got = emit("L-meta-19035", st, p, c["gates"], c["out"])
        credit = [l for l in got.split("\n") if l.startswith("-- Proof layout")]
        assert got.replace(credit[0] + "\n\n", "") == ref, "layout differs from L_meta_19035"
        bad = dict(c); bad["gates"] = c["gates"][:-1] + [["and", c["gates"][-1][1]]]
        assert not check(p["vals"], bad["gates"], bad["out"])[0]
        print("emit128 selftest ok:", len(c["gates"]), "gates, byte-identical to L_meta_19035 apart from the credit line")
        sys.exit(0)
    gj, gid, cj, outp = a
    g = next(x for x in json.load(open(gj))["gaps"] if x["id"] == gid)
    sys.exit(make(gid, g["statement"], json.load(open(cj)), outp))
