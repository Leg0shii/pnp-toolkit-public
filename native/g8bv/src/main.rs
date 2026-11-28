// g8bn: native port of the search checker `chk` of the merged upstream file PEqualNP/Outside/L_meta_26893.lean
// (engine of L_meta_1673, NOT-aware root of L-meta-15028) and of the bound-table driver `#bounds` of gen8b.py.
// Every function below is a literal translation of the Lean definition of the same name; evaluation order kept.
use std::env;
use std::fs;
use std::time::Instant;

const NS: usize = 28; // 1792 bits: wires are numbers below 2^(2*NN)
const NC: usize = 8; // 512 bits: packed 5-bit counters, one per table entry in Q
type S = [u64; NS];
type C = [u64; NC];

fn and<const N: usize>(a: &[u64; N], b: &[u64; N]) -> [u64; N] { let mut o = [0u64; N]; for i in 0..N { o[i] = a[i] & b[i]; } o }
fn or<const N: usize>(a: &[u64; N], b: &[u64; N]) -> [u64; N] { let mut o = [0u64; N]; for i in 0..N { o[i] = a[i] | b[i]; } o }
fn xor<const N: usize>(a: &[u64; N], b: &[u64; N]) -> [u64; N] { let mut o = [0u64; N]; for i in 0..N { o[i] = a[i] ^ b[i]; } o }
fn zero<const N: usize>(a: &[u64; N]) -> bool { a.iter().all(|&x| x == 0) }
fn add<const N: usize>(a: &[u64; N], b: &[u64; N]) -> [u64; N] {
    let mut o = [0u64; N]; let mut c = 0u64;
    for i in 0..N { let (x, c1) = a[i].overflowing_add(b[i]); let (y, c2) = x.overflowing_add(c); o[i] = y; c = (c1 | c2) as u64; }
    assert!(c == 0, "overflow"); o
}
fn lt<const N: usize>(a: &[u64; N], b: &[u64; N]) -> bool { for i in (0..N).rev() { if a[i] != b[i] { return a[i] < b[i]; } } false }
fn sub<const N: usize>(a: &[u64; N], b: &[u64; N]) -> [u64; N] { // truncated subtraction of Nat
    if lt(a, b) { return [0u64; N]; }
    let mut o = [0u64; N]; let mut c = 0u64;
    for i in 0..N { let (x, c1) = a[i].overflowing_sub(b[i]); let (y, c2) = x.overflowing_sub(c); o[i] = y; c = (c1 | c2) as u64; }
    o
}
fn shr<const N: usize>(a: &[u64; N], n: usize) -> [u64; N] {
    let mut o = [0u64; N]; let w = n / 64; let b = n % 64;
    for i in 0..N { if i + w < N { o[i] = a[i + w] >> b; if b > 0 && i + w + 1 < N { o[i] |= a[i + w + 1] << (64 - b); } } }
    o
}
fn shl<const N: usize>(a: &[u64; N], n: usize) -> [u64; N] {
    let mut o = [0u64; N]; let w = n / 64; let b = n % 64;
    for i in (0..N).rev() { if i >= w { o[i] = a[i - w] << b; if b > 0 && i >= w + 1 { o[i] |= a[i - w - 1] >> (64 - b); } } }
    o
}
fn has(z: &C, g: &C) -> bool { for i in 0..NC { if z[i] & g[i] != g[i] { return false; } } true }
fn parse_hex(h: &str) -> S {
    let h = h.trim_start_matches("0x"); let b = h.as_bytes(); let mut o = [0u64; NS]; let mut end = b.len(); let mut i = 0;
    while end > 0 { let st = if end >= 16 { end - 16 } else { 0 }; assert!(i < NS, "number too large"); o[i] = u64::from_str_radix(&h[st..end], 16).unwrap(); i += 1; end = st; }
    o
}

#[derive(Clone, Copy)]
struct W { s: S, a: C, b: C, c: C, r: u8 }
struct X { i: usize, s: S, q: S, u: S }
#[derive(Clone, Copy, PartialEq)]
enum RK { Look, Look1 }
#[derive(Clone, Copy)]
struct Rec { kind: RK, fuel: usize, k: usize, t: usize }
enum Go { N, P(S), Q(S, S), Sx }

struct Data { nn: usize, aa: S, hx: S, hy: S, rawp: [S; 8], tg: S, full: S, fpm: S }
impl Data {
    fn kz(&self, z: usize) -> S {
        let mut x = [0u64; NS];
        for i in 0..8 { if z >> i & 1 == 1 { x = or(&x, &and(&or(&self.rawp[i], &shr(&self.rawp[i], self.nn)), &self.full)); } }
        x
    }
    fn lz(&self, z: usize) -> S { and(&self.aa, &xor(&self.kz(z), &self.full)) }
    fn fz(&self, z: usize) -> S { and(&self.fpm, &xor(&self.kz(z), &self.full)) }
    fn mz(&self, z: usize) -> S { let l = self.lz(z); or(&or(&l, &self.fz(z)), &shl(&l, self.nn)) }
    fn tz(&self, z: usize) -> S { and(&self.tg, &self.mz(z)) }
    fn p_ok(&self, z: usize, q: &[(usize, usize)]) -> bool {
        let t = self.tz(z); let m = self.mz(z);
        if zero(&t) || t == m { return false; }
        q.iter().all(|e| { let me = self.mz(e.0); let te = self.tz(e.0); and(&me, &m) == me && !zero(&te) && te != me })
    }
}

struct Ck<'a> { d: &'a Data, l: S, m: S, g: C, kk: usize, ph: usize, cnt: u64, lim: u64, abort: bool }

fn ins(v: &[W], o: &W) -> Option<Vec<W>> {
    let mut r = Vec::with_capacity(v.len() + 1);
    for (i, w) in v.iter().enumerate() {
        if !lt(&o.s, &w.s) { // w.s <= o.s
            if o.s == w.s { return None; }
            r.push(*o); r.extend_from_slice(&v[i..]); return Some(r);
        }
        r.push(*w);
    }
    r.push(*o); Some(r)
}
fn rm(v: &[W], x: &S, y: &S) -> Vec<W> { v.iter().filter(|w| w.s != *x && w.s != *y).cloned().collect() }

impl<'a> Ck<'a> {
    fn sp(&self, d: bool, s: &S) -> S {
        let sh = shr(s, self.d.nn); let mut o = [0u64; NS];
        for i in 0..NS { let x = s[i] ^ (sh[i] & self.l[i]); o[i] = x & if d { self.l[i] } else { s[i] & self.l[i] }; }
        o
    }
    fn cov(&self, d: bool, v: &[W]) -> S { let mut c = [0u64; NS]; for w in v { c = or(&c, &self.sp(d, &w.s)); } c }
    fn wst(&self, d: bool, v: &[W]) -> S {
        let mut tw = [0u64; NS]; let mut c = [0u64; NS];
        for w in v.iter().rev() { let p = self.sp(d, &w.s); tw = or(&tw, &and(&p, &c)); c = or(&c, &p); }
        xor(&self.l, &tw)
    }
    fn hit(&self, f: &S, e: &S) -> bool { let fe = and(f, e); !zero(&and(&fe, &self.d.hx)) && !zero(&and(&fe, &self.d.hy)) }
    fn hits(&self, f: &S, m: &[S]) -> bool { m.iter().any(|e| self.hit(f, e)) }
    fn flag(&self, d: bool, o: &S, w: &W) -> S { add(&and(&self.sp(d, &w.s), o), &self.d.aa) }
    fn rect(&self, d: bool, o: &S, v: &[W]) -> bool {
        let mut m: Vec<S> = Vec::new();
        for w in v { let f = self.flag(d, o, w); if self.hits(&f, &m) { return true; } m.push(f); }
        false
    }
    fn bip(&self, o: &S, v: &[W]) -> bool {
        let mut cs: Vec<(Vec<S>, Vec<S>)> = Vec::new();
        for w in v {
            let f = self.flag(false, o, w);
            let mut sv: Vec<S> = vec![f]; let mut ov: Vec<S> = Vec::new(); let mut r: Vec<(Vec<S>, Vec<S>)> = Vec::new();
            for c in cs.into_iter() {
                let ha = self.hits(&f, &c.0); let hb = self.hits(&f, &c.1);
                if ha && hb { return true; }
                if ha { sv.extend_from_slice(&c.1); ov.extend_from_slice(&c.0); }
                else if hb { sv.extend_from_slice(&c.0); ov.extend_from_slice(&c.1); }
                else { r.push(c); }
            }
            r.push((sv, ov)); cs = r;
        }
        false
    }
    fn any_e(&self, m: &[S]) -> bool { for i in 0..m.len() { if self.hits(&m[i], &m[i + 1..]) { return true; } } false }
    fn star(&self, o: &S, v: &[W]) -> bool {
        let m: Vec<S> = v.iter().map(|w| self.flag(false, o, w)).collect();
        for i in 0..m.len() {
            let f = &m[i]; let t = &m[i + 1..];
            if self.hits(f, t) {
                if !self.any_e(t) { return true; }
                let mut r: Vec<S> = Vec::new(); let mut done = false;
                for e in t { if !done && self.hit(f, e) { done = true; } else { r.push(*e); } }
                if self.hits(f, &r) { return false; }
                return !self.any_e(&r);
            }
        }
        true
    }
    fn tst(&self, d: bool, e: usize, v: &[W]) -> Option<usize> {
        let n = v.len();
        if n == e { let o = self.wst(d, v); if self.rect(d, &o, v) { None } else { Some(0) } }
        else if n + 1 == e { let o = self.wst(d, v); if self.bip(&o, v) { None } else if self.star(&o, v) { Some(0) } else { Some(1) } }
        else { Some(0) }
    }
    fn cv(&self, d: bool, v: &[W]) -> bool { d || self.cov(false, v) == self.l }
    fn call(&mut self, f: Rec, z: &C, v: &[W]) -> bool {
        self.cnt += 1;
        if self.cnt > self.lim { self.abort = true; return true; }
        match f.kind { RK::Look => self.look(f.fuel, f.k, f.t, z, v), RK::Look1 => self.look1(f.fuel, f.k, f.t, z, v) }
    }
    #[allow(clippy::too_many_arguments)]
    fn mid(&mut self, f: Rec, e: usize, n: usize, z: &C, v: &[W], wa: &W, wc: &W, oa: bool, oc: bool, s: &S, x: &C, y: &C) -> bool {
        let xy = or(x, y);
        let z1 = sub(&add(z, &and(&wa.c, &wc.c)), &xy);
        if !has(&z1, &self.g) { return false; }
        if zero(s) || *s == self.m { return false; }
        let nw = W { s: *s, a: *x, b: *y, c: xy, r: 0 };
        let v2 = match ins(v, &nw) { Some(r) => r, None => return false };
        if oa && oc { let r = rm(&v2, &wa.s, &wc.s); if self.call(f, &z1, &r) { return true; } }
        if n + 1 <= e {
            if oc { let zz = sub(&z1, &wa.c); if has(&zz, &self.g) { let r = rm(&v2, &wc.s, &wc.s); if self.call(f, &zz, &r) { return true; } } }
            if oa { let zz = sub(&z1, &wc.c); if has(&zz, &self.g) { let r = rm(&v2, &wa.s, &wa.s); if self.call(f, &zz, &r) { return true; } } }
        }
        if n + 2 <= e { let zz = sub(&sub(&z1, &wa.c), &wc.c); if has(&zz, &self.g) && self.call(f, &zz, &v2) { return true; } }
        false
    }
    #[allow(clippy::too_many_arguments)]
    fn pair(&mut self, f: Rec, mode: u8, e: usize, np: usize, z: &C, v: &[W], a: &X, c: &X) -> bool {
        let wa = v[a.i]; let wc = v[c.i];
        let ok = |oa: bool, oc: bool| match mode { 0 => oa && oc, 1 => oa || oc, _ => true };
        { // AND gate
            let oa = zero(&xor(&and(&a.u, &c.s), &a.u)); let oc = zero(&xor(&and(&c.u, &a.s), &c.u));
            if ok(oa, oc) && self.mid(f, e, np, z, v, &wa, &wc, oa, oc, &and(&a.s, &c.s), &or(&wa.a, &wc.a), &and(&wa.b, &wc.b)) { return true; }
        }
        { // OR gate
            let oa = zero(&and(&a.u, &c.q)); let oc = zero(&and(&c.u, &a.q));
            if ok(oa, oc) && self.mid(f, e, np, z, v, &wa, &wc, oa, oc, &or(&a.s, &c.s), &and(&wa.a, &wc.a), &or(&wa.b, &wc.b)) { return true; }
        }
        false
    }
    #[allow(clippy::too_many_arguments)]
    fn node(&mut self, f: Rec, d: bool, e: usize, n: usize, z: &C, v: &[W], go: &Go) -> bool {
        let o = self.wst(d, v);
        let xs: Vec<X> = v.iter().enumerate().map(|(i, w)| X { i, s: w.s, q: shr(&w.s, self.d.nn), u: and(&self.sp(d, &w.s), &o) }).collect();
        let mode: u8 = if n <= e { if n + 1 <= e { 2 } else { 1 } } else { 0 };
        let np = n.saturating_sub(1);
        match go {
            Go::N => {
                let fr: Vec<usize> = (0..xs.len()).filter(|&i| v[i].r == 0).collect();
                let fs: Vec<usize> = (0..xs.len()).filter(|&i| v[i].r != 0).collect();
                for i in 0..fr.len() { for j in i + 1..fr.len() { if self.pair(f, mode, e, np, z, v, &xs[fr[i]], &xs[fr[j]]) { return true; } } }
                for &i in &fr { for &j in &fs { if self.pair(f, mode, e, np, z, v, &xs[i], &xs[j]) { return true; } } }
                false
            }
            Go::P(q) => {
                for i in 0..xs.len() { if xs[i].s == *q { for j in 0..xs.len() { if xs[j].s != *q && self.pair(f, mode, e, np, z, v, &xs[i], &xs[j]) { return true; } } } }
                false
            }
            Go::Q(q, q2) => {
                for i in 0..xs.len() { if xs[i].s == *q { for j in 0..xs.len() { if xs[j].s == *q2 && self.pair(f, mode, e, np, z, v, &xs[i], &xs[j]) { return true; } } } }
                false
            }
            Go::Sx => {
                let fs: Vec<usize> = (0..xs.len()).filter(|&i| v[i].r != 0).collect();
                for i in 0..fs.len() { for j in i + 1..fs.len() { if self.pair(f, mode, e, np, z, v, &xs[fs[i]], &xs[fs[j]]) { return true; } } }
                false
            }
        }
    }
    // the wire list after negating a (nots): Some((s, z', v')) or None when the insert meets an equal wire
    fn neg(&self, z: &C, v: &[W], a: &W) -> Option<(S, C, Vec<W>)> {
        let s = xor(&a.s, &self.m); let z1 = sub(z, &a.c);
        let nw = W { s, a: a.b, b: a.a, c: a.c, r: 0 };
        ins(v, &nw).map(|v2| (s, z1, v2))
    }
    fn f2(&mut self, fuel: usize, k: usize, s2: usize, q: &S, q2: &S, z2: &C, v2: &[W]) -> bool {
        if !self.cv(s2 > 0, v2) { return false; }
        let y2 = match self.tst(s2 > 0, k.saturating_sub(1).saturating_sub(s2), v2) { Some(y) => y, None => return false };
        self.node(Rec { kind: RK::Look, fuel, k: k.saturating_sub(3), t: s2 }, s2 > 0, k.saturating_sub(2).saturating_sub(s2).saturating_sub(y2), v2.len(), z2, v2, &Go::Q(*q, *q2))
    }
    fn f1(&mut self, fuel: usize, k: usize, s: usize, q: &S, z1: &C, v1: &[W]) -> bool {
        if !self.cv(s > 0, v1) { return false; }
        let y1 = match self.tst(s > 0, k.saturating_sub(s), v1) { Some(y) => y, None => return false };
        if self.node(Rec { kind: RK::Look, fuel, k: k.saturating_sub(2), t: s }, s > 0, k.saturating_sub(1).saturating_sub(s).saturating_sub(y1), v1.len(), z1, v1, &Go::P(*q)) { return true; }
        if s == 0 { return false; }
        let s2 = s - 1; let e = k.saturating_sub(1).saturating_sub(s2).saturating_sub(y1); let n = v1.len();
        for a in v1.iter() {
            if a.s == *q { continue; }
            if let Some((sn, zn, vn)) = self.neg(z1, v1, a) {
                if n <= e && has(&zn, &self.g) { let r = rm(&vn, &a.s, &a.s); if self.f2(fuel, k, s2, q, &sn, &zn, &r) { return true; } }
                if n + 1 <= e && has(&zn, &self.g) && self.f2(fuel, k, s2, q, &sn, &zn, &vn) { return true; }
            }
        }
        false
    }
    fn mv(&mut self, fuel: usize, k: usize, t: usize, z: &C, v: &[W], y: usize) -> bool {
        let n = v.len();
        if self.node(Rec { kind: RK::Look, fuel, k: k.saturating_sub(1), t }, t > 0, k.saturating_sub(t).saturating_sub(y), n, z, v, &Go::N) { return true; }
        if t == 0 { return false; }
        let s = t - 1; let e = k.saturating_sub(s).saturating_sub(y);
        for a in v.iter() {
            if let Some((sn, zn, vn)) = self.neg(z, v, a) {
                if n <= e && has(&zn, &self.g) { let r = rm(&vn, &a.s, &a.s); if self.f1(fuel, k, s, &sn, &zn, &r) { return true; } }
                if n + 1 <= e && has(&zn, &self.g) && self.f1(fuel, k, s, &sn, &zn, &vn) { return true; }
            }
        }
        false
    }
    fn look(&mut self, fuel: usize, k: usize, t: usize, z: &C, v: &[W]) -> bool {
        if fuel == 0 || v.len() <= 1 { return true; }
        match self.tst(t > 0, (k + 1).saturating_sub(t), v) { None => false, Some(y) => self.mv(fuel - 1, k, t, z, v, y) }
    }
    fn look1(&mut self, fuel: usize, k: usize, t: usize, z: &C, v: &[W]) -> bool {
        if fuel == 0 || v.len() <= 1 { return true; }
        match self.tst(t > 0, (k + 1).saturating_sub(t), v) {
            None => false,
            Some(y) => {
                if self.node(Rec { kind: RK::Look1, fuel: fuel - 1, k: k.saturating_sub(1), t }, t > 0, k.saturating_sub(t).saturating_sub(y), v.len(), z, v, &Go::Sx) { return true; }
                self.mv(self.kk, k, t, z, v, y)
            }
        }
    }
    fn topc(&mut self, k: usize, t: usize, z: &C, v: &[W]) -> bool {
        if v.len() <= 1 { return true; }
        match self.tst(t > 0, (k + 1).saturating_sub(t), v) {
            None => false,
            Some(y) => {
                if self.node(Rec { kind: RK::Look1, fuel: self.kk, k: k.saturating_sub(1), t }, t > 0, k.saturating_sub(t).saturating_sub(y), v.len(), z, v, &Go::Sx) { return true; }
                self.ph == 1 && self.mv(self.kk, k, t, z, v, y)
            }
        }
    }
    fn startv(&mut self, b: &C, t: usize, v: &[W]) -> bool {
        if v.len() > (self.kk + 1).saturating_sub(t) { return false; }
        let mut sc = [0u64; NC]; for w in v { sc = add(&sc, &w.c); }
        let zz = sub(b, &sc);
        has(&zz, &self.g) && self.topc(self.kk, t, &zz, v)
    }
    fn any_sub(&mut self, d: bool, rest: &[W], c: &S, acc: &mut Vec<W>, b: &C, t: usize) -> bool {
        if rest.is_empty() { let v = acc.clone(); return self.startv(b, t, &v); }
        let w = rest[0]; let tl = &rest[1..];
        let c1 = or(c, &self.sp(d, &w.s));
        acc.push(w);
        let r = self.any_sub(d, tl, &c1, acc, b, t);
        acc.pop();
        if r { return true; }
        if or(c, &self.cov(d, tl)) == self.l { self.any_sub(d, tl, c, acc, b, t) } else { false }
    }
}

fn pl(ds: &[usize]) -> C { let mut o = [0u64; NC]; for (j, &d) in ds.iter().enumerate() { assert!(d < 32 && 5 * j + 5 <= NC * 64 - 8, "counter list too long"); let b = 5 * j; o[b / 64] |= (d as u64) << (b % 64); if b % 64 > 59 { o[b / 64 + 1] |= (d as u64) >> (64 - b % 64); } } o }

// chk [] Q Z K t FF 1; returns (value, calls, aborted)
fn chk(d: &Data, q: &[(usize, usize)], z: usize, k: usize, t: usize, lim: u64) -> (bool, u64, bool) {
    let l = d.lz(z); let m = d.mz(z);
    let p: Vec<S> = q.iter().map(|e| d.mz(e.0)).collect();
    let g = pl(&vec![16; q.len()]);
    let b = pl(&q.iter().map(|e| 16 + k.saturating_sub(e.1)).collect::<Vec<_>>());
    let mut v0: Vec<W> = Vec::new();
    for w in d.rawp.iter().rev() {
        let x = and(w, &m);
        if zero(&x) || x == m { continue; }
        let da: Vec<usize> = p.iter().map(|n| zero(&and(&x, n)) as usize).collect();
        let db: Vec<usize> = p.iter().map(|n| (and(&x, n) == *n) as usize).collect();
        let a = pl(&da); let bb = pl(&db);
        let o = W { s: x, a, b: bb, c: or(&a, &bb), r: 3 };
        // addS: sorted insert, an equal wire leaves the list unchanged
        let mut pos = v0.len(); let mut dup = false;
        for (i, w2) in v0.iter().enumerate() { if !lt(&o.s, &w2.s) { if o.s == w2.s { dup = true; } pos = i; break; } }
        if !dup { v0.insert(pos, o); }
    }
    let mut ck = Ck { d, l, m, g, kk: k, ph: 1, cnt: 0, lim, abort: false };
    let mut acc: Vec<W> = Vec::new();
    let r = ck.any_sub(t > 0, &v0, &[0u64; NS], &mut acc, &b, t);
    (r, ck.cnt, ck.abort)
}

fn subs(t: &[(usize, usize)], z: usize) -> Vec<(usize, usize)> { t.iter().filter(|e| (z & e.0) == z && z != e.0).cloned().collect() }

struct Run<'a> { d: &'a Data, lim: u64, calls: u64, aborted: Vec<String> }
impl<'a> Run<'a> {
    fn c(&mut self, q: &[(usize, usize)], z: usize, k: usize, t: usize) -> bool {
        let (r, n, ab) = chk(self.d, q, z, k, t, self.lim); self.calls += n;
        if ab { self.aborted.push(format!("z{} K{} t{}", z, k, t)); }
        r
    }
    fn ok_t(&mut self, q: &[(usize, usize)], z: usize, l: usize, ts: std::ops::Range<usize>) -> bool { for t in ts { if self.c(q, z, l - 1, t) { return false; } } true }
    fn level(&mut self, tb: &[(usize, usize)], k: u32) -> Vec<(usize, usize)> {
        let mut out = Vec::new();
        for z in 0usize..256 {
            if z.count_ones() != k { continue; }
            let q = subs(tb, z);
            if !self.d.p_ok(z, &q) { continue; }
            let mut l = q.iter().map(|e| e.1).max().unwrap_or(0);
            while l < 15 && self.ok_t(&q, z, l + 1, 0..l + 1) { l += 1; }
            out.push((z, l));
        }
        out
    }
}
fn js(t: &[(usize, usize)]) -> String { format!("[{}]", t.iter().map(|e| format!("[{}, {}]", e.0, e.1)).collect::<Vec<_>>().join(", ")) }

fn main() {
    let a: Vec<String> = env::args().collect();
    let txt = fs::read_to_string(&a[2]).expect("data file");
    let tk: Vec<&str> = txt.split_whitespace().collect();
    let nn: usize = tk[0].parse().unwrap();
    assert!(2 * nn + 2 <= NS * 64, "NN too large for this build");
    let n: Vec<S> = (1..13).map(|i| parse_hex(tk[i])).collect();
    let mut full = [0u64; NS]; for i in 0..nn { full[i / 64] |= 1u64 << (i % 64); }
    let mut fpm = [0u64; NS]; fpm[0] = u64::MAX;
    let d = Data { nn, aa: n[0], hx: n[1], hy: n[2], rawp: [n[3], n[4], n[5], n[6], n[7], n[8], n[9], n[10]], tg: n[11], full, fpm };
    let lim: u64 = env::var("G8BN_LIMIT").ok().and_then(|s| s.parse().ok()).unwrap_or(u64::MAX);
    let t0 = Instant::now();
    match a[1].as_str() {
        "chk" => { // chk data Z K t "z:l,z:l,..."
            let q: Vec<(usize, usize)> = if a.len() > 6 && !a[6].is_empty() { a[6].split(',').map(|e| { let mut p = e.split(':'); (p.next().unwrap().parse().unwrap(), p.next().unwrap().parse().unwrap()) }).collect() } else { vec![] };
            let (r, c, ab) = chk(&d, &q, a[3].parse().unwrap(), a[4].parse().unwrap(), a[5].parse().unwrap(), lim);
            println!("CHK {} calls {} aborted {} ms {}", r, c, ab, t0.elapsed().as_millis());
        }
        "bounds" => { // bounds data ROOTMAX POSFLAG
            let rootmax: usize = a[3].parse().unwrap(); let posflag: usize = a[4].parse().unwrap();
            let mut run = Run { d: &d, lim, calls: 0, aborted: vec![] };
            let r3 = run.level(&[], 3);
            let r2 = run.level(&r3, 2);
            let r23: Vec<(usize, usize)> = r2.iter().chain(r3.iter()).cloned().collect();
            let r1 = run.level(&r23, 1);
            let rt: Vec<(usize, usize)> = r1.iter().chain(r2.iter()).chain(r3.iter()).cloned().collect();
            println!("TABLES {{\"rt1\": {}, \"rt2\": {}, \"rt3\": {}, \"ms\": {}, \"calls\": {}}}", js(&r1), js(&r2), js(&r3), t0.elapsed().as_millis(), run.calls);
            let mut lr = 0; let mut posok = 0;
            if d.p_ok(0, &rt) {
                lr = rt.iter().map(|e| e.1).max().unwrap_or(0);
                while lr > 0 && !run.ok_t(&rt, 0, lr, 0..lr) { lr -= 1; }
                println!("ROOT {} ms {}", lr, t0.elapsed().as_millis());
                while lr < rootmax && run.ok_t(&rt, 0, lr + 1, 0..lr + 1) { lr += 1; println!("ROOT {} ms {}", lr, t0.elapsed().as_millis()); }
                if lr == rootmax && lr > 0 && posflag == 1 {
                    posok = 1;
                    for t in 1..lr + 1 { let c0 = run.calls; let b = run.c(&rt, 0, lr, t); if b { posok = 0; } println!("POS {} {} calls {} ms {}", t, b, run.calls - c0, t0.elapsed().as_millis()); }
                }
            }
            println!("DONE {} {} calls {} ms {} aborted {:?}", lr, posok, run.calls, t0.elapsed().as_millis(), run.aborted);
        }
        "verify" => { // verify data LR "r1" "r2" "r3" : calls of the file's own checks only (no failing probe)
            let pt = |x: &str| -> Vec<(usize, usize)> { if x.is_empty() { vec![] } else { x.split(',').map(|e| { let mut p = e.split(':'); (p.next().unwrap().parse().unwrap(), p.next().unwrap().parse().unwrap()) }).collect() } };
            let lr: usize = a[3].parse().unwrap();
            let (r1, r2, r3) = (pt(&a[4]), pt(&a[5]), pt(&a[6]));
            let mut run = Run { d: &d, lim, calls: 0, aborted: vec![] };
            let mut ok = true;
            for e in r3.iter() { if e.1 > 0 && !run.ok_t(&[], e.0, e.1, 0..e.1) { ok = false; } }
            for e in r2.iter() { let q = subs(&r3, e.0); if e.1 > 0 && !run.ok_t(&q, e.0, e.1, 0..e.1) { ok = false; } }
            let r23: Vec<(usize, usize)> = r2.iter().chain(r3.iter()).cloned().collect();
            for e in r1.iter() { let q = subs(&r23, e.0); if e.1 > 0 && !run.ok_t(&q, e.0, e.1, 0..e.1) { ok = false; } }
            let ctab = run.calls; let mtab = t0.elapsed().as_millis();
            let rt: Vec<(usize, usize)> = r1.iter().chain(r2.iter()).chain(r3.iter()).cloned().collect();
            if !run.ok_t(&rt, 0, lr, 0..lr) { ok = false; }
            let croot = run.calls - ctab; let mroot = t0.elapsed().as_millis();
            let mut cmax = 0u64;
            for t in 1..lr + 1 { let c0 = run.calls; if run.c(&rt, 0, lr, t) { ok = false; } cmax = cmax.max(run.calls - c0); }
            let cpos = run.calls - ctab - croot;
            println!("VERIFY {} tab {} root {} pos {} posmax {} total {} ms {} {} {} aborted {:?}", ok, ctab, croot, cpos, cmax, run.calls, mtab, mroot, t0.elapsed().as_millis(), run.aborted);
        }
        _ => panic!("usage: g8bn chk|bounds|verify data ..."),
    }
}
