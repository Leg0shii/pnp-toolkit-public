# config for L-meta-3969: FanInTwo, no NOT gate, 14 gates, wires [x1, x0, x4, x7, x5, x2, b, x6, x3, x1 || b]
# (x : Fin 8 -> Bool, b : Bool); row variable a: bits 0..7 = x, bit 8 = b.  F = edge function of the graph below.
import sys, json
sys.path.insert(0, '/home/pnp/pnp-toolkit/gen/dev/notx')
from common import *
AE = [(0, 1), (1, 2), (2, 3), (0, 4), (1, 5), (2, 6), (3, 7), (4, 6), (5, 7), (7, 4), (8, 0), (8, 3)]
f = f_edges(AE)
order = [1, 0, 4, 7, 5, 2, 8, 6, 3]           # wire k carries bit order[k] of a
cols = [(lambda a, i=i: bool((a >> i) & 1)) for i in order] + [lambda a: bool((a >> 1) & 1) or bool((a >> 8) & 1)]
ones = [(1 << i) | (1 << j) for i, j in AE]
zeros = [a for a in range(512) if not f(a) and all(f(a | (1 << i)) for i in range(9) if not (a >> i) & 1)]
assert len(ones) == 12 and len(zeros) == 12
W = words(ones + zeros, cols)
cfg = {
    "step": "L-meta-3969",
    "title": "Petersen graph minus a vertex, first gate OR(x_0, x_6): no AND/OR/NOT circuit without a NOT gate and with 14 further gates computes the edge function (statement with one vertex split off as a Boolean)",
    "rows": 24, "inputs": W[:9], "extra": W[9:], "ops": ["and", "or"], "ones_const": True, "gate_bound": 14,
    "target": (1 << 12) - 1, "symmetry": "auto",
    "statement": {"shape": "fn_nonot2", "nin": 8, "one_rows": ones, "zero_rows": zeros,
                  "inp_defs": "def inpF (b : Bool) (x : Fin 8 → Bool) : List Bool :=\n"
                              "  [x 1, x 0, x 4, x 7, x 5, x 2, b, x 6, x 3, x 1 || b]\n\n"
                              "def inpOf (a : ℕ) : List Bool := inpF (a.testBit 8) fun (i : Fin 8) => a.testBit ↑i",
                  "subst": {"INPF": "[x10 1, x10 0, x10 4, x10 7, x10 5, x10 2, Bool.false, x10 6, x10 3, x10 1 || Bool.false]",
                            "INPT": "[x11 1, x11 0, x11 4, x11 7, x11 5, x11 2, Bool.true, x11 6, x11 3, x11 1 || Bool.true]"}}
}
json.dump(cfg, open('/home/pnp/pnp-toolkit/gen/config/L-meta-3969.json', 'w'), indent=1)
print('written', W)
