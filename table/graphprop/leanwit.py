"""leanwit.py FILE.lean N OUT.json : read `def witness : Circuit := ⟨[...], out⟩` from a merged proof file into circuit json."""
import re, sys, json
s = open(sys.argv[1]).read(); n = int(sys.argv[2])
m = re.search(r"def witness : Circuit :=\s*⟨\[(.*?)\], (\d+)⟩", s, re.S)
gs = []
for op, args in re.findall(r"⟨\.(and|or|not), \[([\d, ]*)\]⟩", m.group(1)):
    v = [int(x) for x in args.split(",")]
    gs.append([{"and": 0, "or": 1, "not": 2}[op], v[0], v[-1]])
json.dump({"gates": gs, "out": int(m.group(2))}, open(sys.argv[3], "w")); print(len(gs), "gates")
