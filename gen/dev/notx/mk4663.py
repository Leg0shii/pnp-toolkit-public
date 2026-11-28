# config for L-meta-4663: Monotone2, 13 gates, inputs x0..x8, NOT x0, NOT x2 (negated base; rows chosen here)
import sys, json
sys.path.insert(0, '/home/pnp/pnp-toolkit/gen/dev/notx')
from common import *
f = f_edges(EDGES)
ones = [3, 6, 12, 17, 24, 33, 66, 132, 160, 264, 288, 292, 320, 321, 324, 325]     # all minimal ones except class x0 = x2 = 1
zeros = [42, 50, 69, 104, 112, 116, 138, 200, 201, 208, 261, 276, 385, 402]         # all maximal zeros
assert all(f(a) for a in ones) and not any(f(a) for a in zeros)
cols = [(lambda a, i=i: bool((a >> i) & 1)) for i in range(9)] + [(lambda a, i=i: not (a >> i) & 1) for i in (0, 2)]
W = words(ones + zeros, cols)
cfg = {
    "step": "L-meta-4663",
    "title": "Petersen graph minus a vertex, first gates NOT x_0 and NOT x_2 given as inputs: no monotone circuit with 13 gates computes the edge function (16 x 14 rows chosen among the 512 assignments)",
    "rows": 30, "inputs": W[:9], "extra": W[9:], "ops": ["and", "or"], "ones_const": True, "gate_bound": 13,
    "target": (1 << 16) - 1, "symmetry": "auto",
    "statement": {"shape": "fn_mono", "nin": 9, "one_rows": ones, "zero_rows": zeros,
                  "inp_defs": "def inpF (x : Fin 9 → Bool) : List Bool :=\n  List.ofFn x ++ [!x 0, !x 2]\n\n"
                              "def inpOf (a : ℕ) : List Bool := inpF fun (i : Fin 9) => a.testBit ↑i",
                  "subst": {"INPX6": "List.ofFn x6 ++ [!x6 0, !x6 2]"}}
}
json.dump(cfg, open('/home/pnp/pnp-toolkit/gen/config/L-meta-4663.json', 'w'), indent=1)
print('written', len(W), 'base words')
