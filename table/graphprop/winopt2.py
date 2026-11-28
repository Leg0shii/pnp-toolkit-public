"""Generic function-preserving SAT window resynthesis. winopt2.py <circuit.json> <n> <secs> [seed] [maxwin] [allownot]"""
import sys, json, random, time
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from winopt import tables, synth, rebuild
def care(Tin, Tout, full):
    res = []
    def rec(i, mask, bits):
        if not mask: return
        if i == len(Tin): res.append((bits, tuple(1 if mask & t else 0 for t in Tout))); return
        rec(i + 1, mask & Tin[i], bits + (1,)); rec(i + 1, mask & ~Tin[i], bits + (0,))
    rec(0, full, ()); return res
def run(path, n, secs, seed, maxwin, allow_not):
    rnd = random.Random(seed); d = json.load(open(path)); gates = [tuple(g) for g in d['gates']]; out = d['out']
    N = 1 << n; full = (1 << N) - 1; target = tables(n, gates)[out]
    t0 = time.time(); tries = 0; best = len(gates); print('start', best, flush=True)
    while time.time() - t0 < secs:
        tries += 1; G = len(gates); T = tables(n, gates)
        fan = [[] for _ in range(G)]
        for gi, (op, a, b) in enumerate(gates):
            for c in set((a, b)):
                if c >= n: fan[c - n].append(gi)
        dep = [0] * G
        for gi, (op, a, b) in enumerate(gates):
            m = 0
            for c in (a, b):
                if c >= n: m |= dep[c - n] | 1 << (c - n)
            dep[gi] = m
        cone = rnd.random() < 0.4
        if cone:
            size = rnd.randint(4, maxwin + 4); W = {out - n}
            while len(W) < size:
                nb = sorted(set(c - n for g in W for c in gates[g][1:] if c >= n and c - n not in W and all(f in W for f in fan[c - n])))
                if not nb: break
                W.add(rnd.choice(nb))
        else:
            size = rnd.randint(3, maxwin); W = {rnd.randrange(G)}
            while len(W) < size:
                nb = set()
                for g in W:
                    for c in gates[g][1:]:
                        if c >= n: nb.add(c - n)
                    nb.update(fan[g])
                nb -= W
                if not nb: break
                W.add(rnd.choice(sorted(nb)))
        while True:
            wm = sum(1 << g for g in W); add = [g for g in range(G) if g not in W and dep[g] & wm and any(dep[h] >> g & 1 for h in W)]
            if not add: break
            W.update(add)
        if len(W) > maxwin + (5 if cone else 2): continue
        I = sorted(set(c for g in W for c in gates[g][1:] if not (c >= n and c - n in W)))
        if len(I) > 12: continue
        O = sorted(g for g in W if n + g == out or any(f not in W for f in fan[g]))
        cp = care([T[w] for w in I], [T[n + o] for o in O], full)
        if len(cp) > 600: continue
        pats = [p for p, _ in cp]; targets = [[v[j] for _, v in cp] for j in range(len(O))]
        plateau = rnd.random() < 0.3
        res = synth(pats, targets, len(W) - (0 if plateau else 1), allow_not, rnd if plateau else None, 60000 if cone else 20000)
        if res in (None, '?'): continue
        newg, outs = res
        g2, o2 = rebuild(n, gates, out, W, I, O, newg, outs)
        if tables(n, g2)[o2] != target: print('BUG rebuild mismatch', flush=True); continue
        if len(g2) <= len(gates):
            if len(g2) < best:
                best = len(g2); json.dump({'gates': g2, 'out': o2}, open(path.replace('.json', '') + '.best%d.json' % seed, 'w'))
                print('IMPROVED', best, 'tries', tries, round(time.time() - t0), flush=True)
            gates, out = g2, o2
    print('end', best, 'tries', tries, flush=True)
if __name__ == '__main__':
    a = sys.argv
    run(a[1], int(a[2]), float(a[3]), int(a[4]) if len(a) > 4 else 1, int(a[5]) if len(a) > 5 else 9, len(a) > 6)
