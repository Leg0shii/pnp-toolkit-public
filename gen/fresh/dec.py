import sys, itertools
A,B,N,nb,np_ = map(int, open('../csearch/g11_17.txt').readline().split())
base = list(map(int, open('../csearch/g11_17.txt').read().split('\n')[1].split()))
G11 = [(0,9),(0,10),(1,4),(1,8),(2,5),(2,10),(3,6),(3,7),(4,8),(4,10),(5,8),(5,9),(6,7),(6,10),(7,9),(8,9)]
# identify vertex of each base word: edge rows
name = {}
for w in base:
    es = [G11[i] for i in range(A) if (w >> i) & 1]
    v = set(es[0]).intersection(*map(set, es)) if len(es) > 1 else None
    name[w] = 'x%d' % list(v)[0]
names = dict(name)
# closure up to 3 gates lazily
def expand(rounds):
    for _ in range(rounds):
        items = list(names.items())
        for (a, na), (b, nb_) in itertools.combinations(items, 2):
            for w, s in ((a | b, '(%s|%s)' % (na, nb_)), (a & b, '(%s&%s)' % (na, nb_))):
                if w not in names or len(s) < len(names[w]): names[w] = s
        if len(names) > 200000: break
expand(2)
T = (1 << A) - 1
def nm(w):
    if w in names: return names[w]
    if w >> A == 0: return 'TOP{' + ','.join('%d-%d' % G11[i] for i in range(A) if (w >> i) & 1) + '}'
    return '?%x' % w
lvl = int(sys.argv[2]) if len(sys.argv) > 2 else 17
from collections import Counter
cnt = Counter()
for line in open(sys.argv[1]):
    k, ws = line.strip().split(':')
    if int(k) != lvl: continue
    ws = list(map(int, ws.split(',')))
    gates = [nm(w) for w in ws if w not in name]
    missing = sorted(set(name.values()) - set(name[w] for w in ws if w in name), key=lambda s: int(s[1:]))
    print(k, 'K=%d' % (int(k) + 1 - len(ws)), ' '.join(gates), '| consumed:', ' '.join(missing))
