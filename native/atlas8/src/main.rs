// atlas8: native port of Atlas.run (table/notgate8/search.py). Same rows in the same order, same keys, same hints.
// Input (stdin, whitespace separated):
//   n0 top maxrows npairs sbmode nmirror
//   roots[n0]                       input indices (<9)
//   T                               target word, hex (512 bits)
//   pairs: npairs * (p q)           row numbers (<512)
//   sb: sbmode 0 none, 1 one int, 2 six ints
//   mirror: nmirror * (i j)
// Output: "FAIL <why>" or "OK <total> <nhints>", hints line, then per level:
//   "L <k> <nrows> <nmk>", rows "<parent> <ix> <iy> <op> <mask> <hint> <key>", mk rows "<key> <val>".
use std::collections::{HashMap as StdMap, HashSet as StdSet};
use std::hash::{BuildHasherDefault, Hasher};
// fast multiply-rotate hasher (lookups only: no output depends on iteration order)
#[derive(Default)]
struct Fx(u64);
impl Hasher for Fx {
    fn finish(&self) -> u64 { self.0 }
    fn write(&mut self, b: &[u8]) { let mut c = b.chunks_exact(8); for x in &mut c { self.write_u64(u64::from_le_bytes(x.try_into().unwrap())); } for &x in c.remainder() { self.write_u64(x as u64); } }
    fn write_u64(&mut self, x: u64) { self.0 = (self.0.rotate_left(5) ^ x).wrapping_mul(0x517c_c1b7_2722_0a95); }
    fn write_usize(&mut self, x: usize) { self.write_u64(x as u64); }
    fn write_u8(&mut self, x: u8) { self.write_u64(x as u64); }
}
type HashMap<K, V> = StdMap<K, V, BuildHasherDefault<Fx>>;
type HashSet<K> = StdSet<K, BuildHasherDefault<Fx>>;
use std::io::{self, Read, Write};

type W = [u64; 8];
type S = [u64; 4];
const P: u128 = 2305843009213693951;
const ZERO: W = [0; 8];
const FULL: W = [u64::MAX; 8];

fn wand(a: &W, b: &W) -> W { let mut r = [0u64; 8]; for i in 0..8 { r[i] = a[i] & b[i]; } r }
fn wor(a: &W, b: &W) -> W { let mut r = [0u64; 8]; for i in 0..8 { r[i] = a[i] | b[i]; } r }
fn wnot(a: &W) -> W { let mut r = [0u64; 8]; for i in 0..8 { r[i] = !a[i]; } r }
fn binw(op: u8, a: &W, b: &W) -> W {
    match op { 0 => wand(a, b), 1 => wor(a, b), 2 => wand(a, &wnot(b)), _ => wand(&wnot(a), b) }
}
fn sbin(op: u8, a: &S, b: &S, m: &S) -> S {
    let mut r = [0u64; 4];
    for i in 0..4 {
        r[i] = match op { 0 => a[i] & b[i], 1 => a[i] | b[i], 2 => a[i] & !b[i] & m[i], _ => !a[i] & b[i] & m[i] };
    }
    r
}
fn bit(w: &W, r: usize) -> bool { (w[r >> 6] >> (r & 63)) & 1 == 1 }
fn setbit(w: &mut W, r: usize) { w[r >> 6] |= 1u64 << (r & 63); }
fn inp(j: usize) -> W { let mut w = ZERO; for r in 0..512 { if (r >> j) & 1 == 1 { setbit(&mut w, r); } } w }
fn key_word(v: &W) -> u128 {
    // v mod (2^61 - 1), then the cubic key of search.py
    let mut n: u128 = 0;
    for i in (0..8).rev() {
        // n = (n * 2^64 + v[i]) mod P ; 2^64 mod P = 8
        n = (n * 8 + (v[i] as u128 % P)) % P;
    }
    (((n * n) % P) * (n + 7) + 971 * n) % P
}
fn shl(w: &W, d: usize) -> W {
    let mut r = ZERO; let q = d / 64; let s = d % 64;
    for i in (0..8).rev() {
        if i < q { continue; }
        let mut v = w[i - q] << s;
        if s > 0 && i > q { v |= w[i - q - 1] >> (64 - s); }
        r[i] = v;
    }
    r
}
fn shr(w: &W, d: usize) -> W {
    let mut r = ZERO; let q = d / 64; let s = d % 64;
    for i in 0..8 {
        if i + q >= 8 { continue; }
        let mut v = w[i + q] >> s;
        if s > 0 && i + q + 1 < 8 { v |= w[i + q + 1] << (64 - s); }
        r[i] = v;
    }
    r
}
struct Swap { a: W, b: W, k: W, d: usize }
fn mk_swap(i0: usize, j0: usize) -> Swap {
    let (i, j) = if i0 > j0 { (j0, i0) } else { (i0, j0) };
    let mut a = ZERO; let mut b = ZERO;
    for r in 0..512 {
        let bi = (r >> i) & 1 == 1; let bj = (r >> j) & 1 == 1;
        if bi && !bj { setbit(&mut a, r); }
        if bj && !bi { setbit(&mut b, r); }
    }
    let k = wnot(&wor(&a, &b));
    Swap { a, b, k, d: (1usize << j) - (1usize << i) }
}
fn swapw(w: &W, sw: &[Swap]) -> W {
    let mut w = *w;
    for s in sw {
        w = wor(&wor(&wand(&w, &s.k), &shl(&wand(&w, &s.a), s.d)), &shr(&wand(&w, &s.b), s.d));
    }
    w
}
struct Row { parent: usize, ix: usize, iy: usize, op: u8, mask: u64, hint: usize, gates: Vec<(u8, u8, u8)> }

fn main() {
    let mut s = String::new(); io::stdin().read_to_string(&mut s).unwrap();
    let mut it = s.split_whitespace();
    let mut nx = || it.next().unwrap().to_string();
    let n0: usize = nx().parse().unwrap(); let top: usize = nx().parse().unwrap();
    let maxrows: usize = nx().parse().unwrap(); let npairs: usize = nx().parse().unwrap();
    let sbmode: usize = nx().parse().unwrap(); let nmirror: usize = nx().parse().unwrap();
    let roots: Vec<usize> = (0..n0).map(|_| nx().parse().unwrap()).collect();
    let th = nx(); let mut t = ZERO;
    { let hx = format!("{:0>128}", th); for i in 0..8 { let p = &hx[128 - 16 * (i + 1)..128 - 16 * i]; t[i] = u64::from_str_radix(p, 16).unwrap(); } }
    let pairs: Vec<(usize, usize)> = (0..npairs).map(|_| { let p: usize = nx().parse().unwrap(); let q: usize = nx().parse().unwrap(); (p, q) }).collect();
    let sb: Vec<i64> = match sbmode { 0 => vec![], 1 => { let v: i64 = nx().parse().unwrap(); vec![v; 6] }, _ => (0..6).map(|_| nx().parse().unwrap()).collect() };
    let mirror: Vec<Swap> = (0..nmirror).map(|_| { let i: usize = nx().parse().unwrap(); let j: usize = nx().parse().unwrap(); mk_swap(i, j) }).collect();
    let out = io::stdout(); let mut out = io::BufWriter::new(out.lock());

    let r: Vec<W> = roots.iter().map(|&j| inp(j)).collect();
    let mut bm: S = [0; 4]; for i in 0..npairs { bm[i >> 6] |= 1u64 << (i & 63); }
    let sig = |w: &W| -> (S, S) {
        let mut a = [0u64; 4]; let mut b = [0u64; 4];
        for (i, &(p, q)) in pairs.iter().enumerate() {
            if bit(w, p) { a[i >> 6] |= 1u64 << (i & 63); }
            if bit(w, q) { b[i >> 6] |= 1u64 << (i & 63); }
        }
        (a, b)
    };
    let first: Vec<(W, S, S)> = r.iter().map(|w| { let (a, b) = sig(w); (*w, a, b) }).collect();
    // dead-row tables (6 roots only)
    let mut ch: Vec<(W, HashMap<W, usize>)> = Vec::new();
    if sbmode != 0 {
        assert!(n0 == 6);
        for j in 0..6 {
            let d = wnot(&r[j]); let mut tab: HashMap<W, usize> = HashMap::default();
            for op in 0..4u8 { for a in 0..6 { for b in 0..6 {
                let v = wand(&binw(op, &r[a], &r[b]), &d);
                tab.entry(v).or_insert(op as usize * 36 + a * 6 + b);
            } } }
            ch.push((d, tab));
        }
    }
    let mut hints: Vec<u128> = vec![0];
    let mut hpos: HashMap<u128, usize> = HashMap::default(); hpos.insert(0, 0);
    let nt = wnot(&t);
    if first.iter().any(|f| f.0 == t || f.0 == nt) { writeln!(out, "FAIL target is a root word").unwrap(); return; }

    let mut levels: Vec<(usize, Vec<Row>, Vec<u128>, Vec<(u128, usize)>)> = Vec::new();
    let mut cur: Vec<Row> = vec![Row { parent: 0, ix: 0, iy: 0, op: 0, mask: (1u64 << n0) - 1, hint: 0, gates: vec![] }];
    let mut total: usize = 1;
    let mut k = top;
    while k >= 1 {
        let mut nxt: HashMap<Vec<W>, usize> = HashMap::default();
        let mut order: Vec<Row> = Vec::new(); let mut keys: Vec<u128> = Vec::new();
        let mut mseen: HashSet<Vec<W>> = HashSet::default(); let mut mk: Vec<(u128, usize)> = Vec::new();
        for (pi, row) in cur.iter().enumerate() {
            if row.hint != 0 { continue; }
            let mut bank: Vec<(W, S, S)> = first.clone();
            for &(ia, ib, op) in &row.gates {
                let a = bank[ia as usize]; let b = bank[ib as usize];
                bank.push((binw(op, &a.0, &b.0), sbin(op, &a.1, &b.1, &bm), sbin(op, &a.2, &b.2, &bm)));
            }
            let idx: Vec<usize> = (0..bank.len()).filter(|&i| (row.mask >> i) & 1 == 1).collect();
            let n = idx.len();
            let ws: Vec<&(W, S, S)> = idx.iter().map(|&i| &bank[i]).collect();
            let words: Vec<W> = ws.iter().map(|w| w.0).collect();
            let cols: Vec<S> = ws.iter().map(|w| { let mut c = [0u64; 4]; for i in 0..4 { c[i] = w.1[i] ^ w.2[i]; } c }).collect();
            for x in 0..n { for y in (x + 1)..n {
                // cover of everything except x and y
                let mut base = [0u64; 4];
                for tt in 0..n { if tt != x && tt != y { for i in 0..4 { base[i] |= cols[tt][i]; } } }
                for op in 0..4u8 {
                    let zw = binw(op, &ws[x].0, &ws[y].0);
                    let z1 = sbin(op, &ws[x].1, &ws[y].1, &bm); let z2 = sbin(op, &ws[x].2, &ws[y].2, &bm);
                    let mut zc = [0u64; 4]; for i in 0..4 { zc[i] = z1[i] ^ z2[i]; }
                    for ka in [false, true] { for kb in [false, true] {
                        let ln = 1 + n - (if ka { 0 } else { 1 }) - (if kb { 0 } else { 1 });
                        if ln > k { continue; }
                        let mut cov = [0u64; 4];
                        for i in 0..4 { cov[i] = zc[i] | base[i] | (if ka { cols[x][i] } else { 0 }) | (if kb { cols[y][i] } else { 0 }); }
                        if cov != bm { continue; }
                        if zw == ZERO || zw == FULL || words.contains(&zw) { continue; }
                        let restidx: Vec<usize> = (0..n).filter(|&tt| !((tt == x && !ka) || (tt == y && !kb))).map(|tt| idx[tt]).collect();
                        let mut cwl: Vec<W> = Vec::with_capacity(restidx.len() + 1);
                        cwl.push(zw); for &i in &restidx { cwl.push(bank[i].0); }
                        let mut cw = cwl.clone(); cw.sort_unstable(); cw.dedup();
                        if cw.iter().any(|w| *w == t) { writeln!(out, "FAIL target reached at level {}", k - 1).unwrap(); return; }
                        if nxt.contains_key(&cw) || mseen.contains(&cw) { continue; }
                        if !mirror.is_empty() {
                            let mut mcw: Vec<W> = cw.iter().map(|w| swapw(w, &mirror)).collect(); mcw.sort_unstable(); mcw.dedup();
                            if mcw != cw { if let Some(&v) = nxt.get(&mcw) {
                                let ks: u128 = cw.iter().map(key_word).sum();
                                mseen.insert(cw); mk.push((ks, 2 * v + 1)); continue;
                            } }
                        }
                        let nb = bank.len();
                        let mut nm: u64 = 1u64 << nb; for &i in &restidx { nm |= 1u64 << i; }
                        let mut hint = 0usize;
                        if sbmode != 0 && k - 1 >= 1 {
                            // dead(cwl, k-1)
                            let kk = (k - 1) as i64; let mut best: Option<(usize, u128)> = None;
                            for j in 0..6 {
                                let (d, tab) = &ch[j];
                                let mut pool: Vec<W> = r.iter().map(|w| wand(w, d)).collect();
                                let mut c: i64 = 0; let mut cs: Vec<usize> = Vec::new(); let mut okk = true;
                                for w in &cwl {
                                    let m = wand(w, d);
                                    if m == ZERO || m == *d { c += 1; continue; }
                                    let nm2 = wand(&wnot(w), d);
                                    if pool.contains(&m) || pool.contains(&nm2) { continue; }
                                    let b = if let Some(&b) = tab.get(&m) { b } else if let Some(&b) = tab.get(&nm2) { b } else { okk = false; break; };
                                    cs.push(b);
                                    let (op2, a2, b2) = (b / 36, b / 6 % 6, b % 6);
                                    pool.push(wand(&binw(op2 as u8, &r[a2], &r[b2]), d));
                                }
                                if !okk || cs.len() > 7 { continue; }
                                if kk + (cs.len() as i64) < sb[j] + c {
                                    let mut h: u128 = (j as u128 + 1) + 8 * cs.len() as u128;
                                    for (tt, &b) in cs.iter().enumerate() { h += (b as u128) << (6 + 8 * tt); }
                                    if best.is_none() || cs.len() < best.unwrap().0 { best = Some((cs.len(), h)); }
                                }
                            }
                            if let Some((_, h)) = best {
                                hint = match hpos.get(&h) { Some(&p) => p, None => { hints.push(h); hpos.insert(h, hints.len() - 1); hints.len() - 1 } };
                            }
                        }
                        let ks: u128 = cw.iter().map(key_word).sum();
                        nxt.insert(cw, order.len());
                        let mut g = row.gates.clone(); g.push((idx[x] as u8, idx[y] as u8, op));
                        order.push(Row { parent: pi, ix: idx[x], iy: idx[y], op, mask: nm, hint, gates: g });
                        keys.push(ks);
                        if total + order.len() > maxrows { writeln!(out, "FAIL too many rows").unwrap(); return; }
                    } }
                }
            } }
        }
        total += order.len();
        let empty = order.is_empty();
        levels.push((k - 1, std::mem::take(&mut cur), keys, mk));
        cur = order;
        // the rows of level k-1 are in `cur`; store them when the loop ends or continues
        if empty { break; }
        k -= 1;
    }
    if hints.len() > 511 { writeln!(out, "FAIL too many hints").unwrap(); return; }
    writeln!(out, "OK {} {}", total, hints.len()).unwrap();
    writeln!(out, "{}", hints.iter().map(|h| h.to_string()).collect::<Vec<_>>().join(" ")).unwrap();
    // levels[i] = (k-1, rows of level k (parents), keys of level k-1, mk of level k-1); rows of level k-1 are the next entry's parents or `cur`
    let nl = levels.len();
    for i in 0..nl {
        let lvl = levels[i].0;
        let rows: &Vec<Row> = if i + 1 < nl { &levels[i + 1].1 } else { &cur };
        writeln!(out, "L {} {} {}", lvl, rows.len(), levels[i].3.len()).unwrap();
        for (ri, rw) in rows.iter().enumerate() {
            writeln!(out, "{} {} {} {} {} {} {}", rw.parent, rw.ix, rw.iy, rw.op, rw.mask, rw.hint, levels[i].2[ri]).unwrap();
        }
        for (a, b) in &levels[i].3 { writeln!(out, "{} {}", a, b).unwrap(); }
    }
}
