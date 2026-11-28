import itertools, sys
NETS = {7: [[(0,6),(2,3),(4,5)],[(0,2),(1,4),(3,6)],[(0,1),(2,5),(3,4)],[(1,2),(4,6)],[(2,3),(4,5)],[(1,2),(3,4),(5,6)]],
        5: [[(0,3),(1,4)],[(0,2),(1,3)],[(0,1),(2,4)],[(1,2),(3,4)],[(2,3)]],
        6: [[(0,5),(1,3),(2,4)],[(1,2),(3,4)],[(0,3),(2,5)],[(0,1),(2,3),(4,5)],[(1,2),(3,4)]],
        8: [[(0,2),(1,3),(4,6),(5,7)],[(0,4),(1,5),(2,6),(3,7)],[(0,1),(2,3),(4,5),(6,7)],[(2,4),(3,5)],[(1,4),(3,6)],[(1,2),(3,4),(5,6)]],
        9: [[(0,3),(1,7),(2,5),(4,8)],[(0,7),(2,4),(3,8),(5,6)],[(0,2),(1,3),(4,5),(7,8)],[(1,4),(3,6),(5,7)],[(0,1),(2,4),(3,5),(6,8)],[(2,3),(4,5),(6,7)],[(1,2),(3,4),(5,6)]]}
def circuit(n, k):
    """threshold >= k of n: output wire index n-k of ascending sort (wire j holds the (j+1)-th smallest). gates (isOr,a,b)"""
    net = NETS[n]; cur = list(range(n)); gates = []
    for layer in net:
        for i, j in layer:
            a, b = cur[i], cur[j]
            gates.append((False, a, b)); lo = n + len(gates) - 1
            gates.append((True, a, b)); hi = n + len(gates) - 1
            cur[i], cur[j] = lo, hi
    out = cur[n - k]
    # prune
    need = set(); st = [out]
    while st:
        w = st.pop()
        if w < n or w in need: continue
        need.add(w); o, a, b = gates[w - n]; st += [a, b]
    order = sorted(need); mp = {w: w for w in range(n)}; g2 = []
    for w in order:
        o, a, b = gates[w - n]; g2.append((o, mp[a], mp[b])); mp[w] = n + len(g2) - 1
    return g2, mp[out]
def check(n, k, gates, out):
    for x in range(1 << n):
        W = [x >> i & 1 for i in range(n)]
        for o, a, b in gates: W.append(W[a] | W[b] if o else W[a] & W[b])
        if W[out] != (bin(x).count('1') >= k): return False
    return True
if __name__ == '__main__':
    for n in NETS:
        res = []
        for k in range(1, n + 1):
            g, o = circuit(n, k); res.append((k, len(g), check(n, k, g, o)))
        print(n, res)
