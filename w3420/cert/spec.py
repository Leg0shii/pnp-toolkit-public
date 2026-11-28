#!/usr/bin/env python3
"""Reference implementation (specification) of the live-set search for L-meta-3420 / search hypothesis of PR #6816.

Words are 24-bit integers.  Bits 0..11 = edge rows ("E part"), bits 12..23 = independent-set rows ("I part").
Target T = 4095.  A state is (L, s): L = sorted tuple of distinct live words, s = number of steps still allowed.
K = s + 1 - len(L) is the number of extra reads that the rest of the circuit can still afford.

search(L, s) returns the number of states visited (DFS, no memo, no symmetry) and raises Found if [T] is reached.
"""
import sys
BASE = [5521457, 8532035, 3227782, 430348, 11083800, 113184, 902208, 13501056, 15731968, 5689661]
T = 4095
ONES = (1 << 24) - 1

def E(w):  return w & 0xFFF                  # edge rows where w is 1
def NI(w): return (~(w >> 12)) & 0xFFF       # independent rows where w is 0 (bit m-12)

def dominated(w, d):
    """d is at least as good as w: E(w) <= E(d) and I(d) <= I(w)   (the test of PR #6816)."""
    return (w & 4095) & ~d == 0 and (d & ~w) & 16773120 == 0

def covered(L):
    """Every cell (e, m) of the 12 x 12 grid lies in P(w) = E(w) x NI(w) for some w in L."""
    for e in range(12):
        acc = 0
        for w in L:
            if (w >> e) & 1: acc |= NI(w)
        if acc != 0xFFF: return False
    return True

def conflict_graph(L):
    """rows[i], cols[i]: the hull rows x cols of the private cells of L[i] (cells covered by L[i] only);
    adj[i]: set of j != i whose hull meets the hull of i."""
    n = len(L)
    twice = []
    for e in range(12):
        once = two = 0
        for w in L:
            if (w >> e) & 1:
                two |= once & NI(w); once |= NI(w)
        twice.append(two)
    rows = [0] * n; cols = [0] * n
    for i, w in enumerate(L):
        for e in range(12):
            if (w >> e) & 1:
                p = NI(w) & ~twice[e]
                if p: rows[i] |= 1 << e; cols[i] |= p
    adj = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if rows[i] & rows[j] and cols[i] & cols[j]:
                adj[i].add(j); adj[j].add(i)
    return rows, cols, adj

def sub_cover(L, members, hr, hc):
    """Do the words L[i], i in members, cover the rectangle hr x hc ?"""
    for e in range(12):
        if (hr >> e) & 1:
            acc = 0
            for i in members:
                if (L[i] >> e) & 1: acc |= NI(L[i])
            if acc & hc != hc: return False
    return True

def class_rule(L, K):
    """Necessary condition for a state with at most K future extra reads (see NOTES-search.md):
    there is a map c from the conflict vertices to {0..K} with
      (1) c(x) != c(y) for adjacent x, y;
      (2) for every i >= 1 the words {x : 1 <= c(x) <= i} together with all non-conflict words cover
          the hull of the union of the private cells of {x : c(x) = i}.
    Returns True if such a map exists (state kept), False if not (state pruned)."""
    rows, cols, adj = conflict_graph(L)
    V = [i for i in range(len(L)) if adj[i]]
    if not V: return True
    if K == 0: return False
    free = [i for i in range(len(L)) if not adj[i]]
    V.sort(key=lambda i: (-len(adj[i]), i))
    c = {}
    def ok_partial(pos):
        # optimistic check: unassigned vertices are counted in every cover set
        unassigned = V[pos:]
        for i in range(1, K + 1):
            cls = [v for v in c if c[v] == i]
            if not cls: continue
            hr = hc = 0
            for v in cls: hr |= rows[v]; hc |= cols[v]
            members = free + unassigned + [v for v in c if 1 <= c[v] <= i]
            if not sub_cover(L, members, hr, hc): return False
        return True
    def go(pos):
        if pos == len(V): return True
        v = V[pos]
        for col in range(K + 1):
            if any(c.get(u) == col for u in adj[v]): continue
            c[v] = col
            if ok_partial(pos + 1) and go(pos + 1): return True
            del c[v]
        return False
    return go(0)

class Found(Exception): pass

SIDE = 'dom'     # side condition on a new gate word w = a op b:
                 #   'dom'  : w not dominated by 0, ones, a, b   (given by the search hypothesis of PR #6816)
                 #   'neq'  : w != a and w != b                  (given by Nodup in the original statement)
                 #   'none' : no condition at all
def side_ok(w, a, b):
    if SIDE == 'dom':  return not (dominated(w, 0) or dominated(w, ONES) or dominated(w, a) or dominated(w, b))
    if SIDE == 'neq':  return w != a and w != b
    return True

def children(L, s, max_rule_k=99):
    """All successor states (as sorted tuples) of (L, s) that survive the pruning rules."""
    n = len(L); out = []
    for i in range(n):
        for j in range(i + 1, n):
            a, b = L[i], L[j]
            for w in (a & b, a | b):
                if not side_ok(w, a, b): continue
                for ka in (0, 1):
                    for kb in (0, 1):
                        n2 = n - 1 + ka + kb
                        if n2 > s: continue                      # more live words than the remaining steps can use up
                        L2 = [x for k, x in enumerate(L) if not (k == i and not ka) and not (k == j and not kb)] + [w]
                        if n2 == 1:
                            if w == T: raise Found(L)
                            continue
                        L2.sort()
                        if not covered(L2): continue
                        if s - 1 == 0: continue
                        K2 = s - n2                              # = (s-1) + 1 - n2
                        if K2 <= max_rule_k and not class_rule(L2, K2): continue
                        out.append(tuple(L2))
    return out

def search(L, s, max_rule_k=99):
    count = 1
    for L2 in children(L, s, max_rule_k):
        count += search(L2, s - 1, max_rule_k)
    return count

if __name__ == '__main__':
    steps = int(sys.argv[1]) if len(sys.argv) > 1 else 14
    if len(sys.argv) > 2: SIDE = sys.argv[2]
    total = 0
    for root in (tuple(sorted(BASE[:9])), tuple(sorted(BASE))):
        try:
            c = search(root, steps)
            print('root with %d words, %d steps: no circuit; DFS nodes = %d' % (len(root), steps, c)); total += c
        except Found as f:
            print('root with %d words, %d steps: FOUND a circuit (last state %s)' % (len(root), steps, f.args[0]))
    print('total DFS nodes', total)
