"""Crown steps: RepSizeAtMost (fun u v : Fin N => decide (u ≠ v)) B. usage: crownauto.py <gaps.json> <ID> <out.lean> [ignored]
exit 0 written, 3 bound missed, 4 other shape."""
import json, sys, re, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import crown
def parse(st):
    m = re.fullmatch(r'PEqualNP\.Represents\.RepSizeAtMost \(fun \(?u v : Fin \(?(\d+)[^=]*=> (?:Decidable\.)?decide \(u ≠ v\)\) \(?(\d+)(?: : ℕ\))?', st.strip())
    return (int(m.group(1)), int(m.group(2))) if m else None
if __name__ == '__main__':
    gp, gid, outp = sys.argv[1:4]
    st = next(x['statement'] for x in json.load(open(gp))['gaps'] if x['id'] == gid)
    p = parse(st)
    if not p: print('other shape'); sys.exit(4)
    n, bound = p
    best = None
    for r in range(1, n + 1):
        if n % r: continue
        g, o = crown.build(r, n // r)
        if best is None or len(g) < len(best[0]): best = (g, o)
    g, o = crown.build2(n)
    if len(g) < len(best[0]): best = (g, o)
    raw, tab = crown.check(n, *best)
    print(gid, 'crown', n, 'bound', bound, 'gates', len(best[0]))
    if len(best[0]) > bound: sys.exit(3)
    open(outp, 'w').write(crown.lean(n, best[0], best[1], raw, tab, gid.replace('-', '_'), st.strip()))
