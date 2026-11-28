"""winrun.py CIRCUIT.json N SECS SEED MAXWIN ALLOWNOT B : winopt2 with numpy input columns (fast at 15-21 inputs)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gp, winopt, winopt2


def tables(n, gates):
    W = list(gp.cols(n)); full = (1 << (1 << n)) - 1
    for op, a, b in gates:
        W.append(W[a] & W[b] if op == 0 else (W[a] | W[b] if op == 1 else full & ~W[a]))
    return W


winopt.tables = tables; winopt2.tables = tables
if __name__ == "__main__":
    a = sys.argv
    winopt2.run(a[1], int(a[2]), float(a[3]), int(a[4]), int(a[5]), a[6] == "1")
