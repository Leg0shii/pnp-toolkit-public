// Recursive gate-elimination search (exploration only).
// alive(F, l, k): is there a run (AND/OR steps, keep flags) from the live set l to the target within k steps,
// on the sub-grid of rows untouched by the vertex set F (inputs fixed to 0)?
// Pruning: size, cover, class rule (rule.py), and the RESTRICTION rule (tkind94, L-meta-1673 Min.const):
//   for v not in F: c = number of distinct live words constant on grid F+v, P = their other distinct images;
//   a minimal solution needs some S0 subset of P with alive(F+v, S0, k - c).
// Memo over (F, k, l).  Counts memo entries (~ size of a Lean certificate table).
//   ./cs2 inst.txt [ELIMDEPTH]      (ELIMDEPTH = max |F| at which the restriction rule is applied)
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
typedef uint32_t u32;
typedef vector<u64> St;

static int A, B, N, NB;
static u32 LOW;
static vector<u64> base10;
static int ELIMDEPTH = 99, SUBS1 = 0;

struct G { u32 act1; u32 act0; u64 all; };
static G grid(int F) {
    u64 touch = 0;
    for (int v = 0; v < NB; v++) if ((F >> v) & 1) touch |= base10[v];
    G g;
    g.act1 = (u32)(~touch & ((1ULL << A) - 1));
    g.act0 = (u32)(~(touch >> A) & LOW);
    g.all = (u64)g.act1 | ((u64)g.act0 << A);
    return g;
}

struct CS { u32 r[16]; };
static inline void cz(CS &c) { memset(c.r, 0, sizeof c.r); }
static inline bool cinter(const CS &a, const CS &b) { for (int e = 0; e < A; e++) if (a.r[e] & b.r[e]) return true; return false; }
static inline bool csub(const CS &a, const CS &b) { for (int e = 0; e < A; e++) if (a.r[e] & ~b.r[e]) return false; return true; }
static inline void cor(CS &a, const CS &b) { for (int e = 0; e < A; e++) a.r[e] |= b.r[e]; }
static inline CS rectW(const G &g, u64 x) {
    CS c;
    u32 J = (u32)(~(x >> A)) & g.act0;
    for (int e = 0; e < 16; e++) c.r[e] = (e < A && ((g.act1 >> e) & 1) && ((x >> e) & 1)) ? J : 0;
    return c;
}
static inline CS hull(const CS &p) {
    u32 cols = 0;
    for (int e = 0; e < A; e++) cols |= p.r[e];
    CS h;
    for (int e = 0; e < 16; e++) h.r[e] = (e < A && p.r[e]) ? cols : 0;
    return h;
}
struct Item { CS a, h; };
static long long nodes = 0;
static bool go(int K, const CS &base, const vector<Item> &items, size_t idx, vector<CS> &us, vector<CS> &hs, vector<CS> &cs) {
    if (idx == items.size()) return true;
    const Item &it = items[idx];
    CS bc = base;
    for (size_t q = idx + 1; q < items.size(); q++) cor(bc, items[q].a);
    for (int j = 0; j <= K; j++) {
        if (cinter(us[j], it.h)) continue;
        nodes++;
        CS su = us[j], sh = hs[j], sc = cs[j];
        cor(us[j], it.h); hs[j] = hull(us[j]); cor(cs[j], it.a);
        bool ok = true; CS pre; cz(pre);
        for (int i = 1; i <= K && ok; i++) { cor(pre, cs[i]); CS t = bc; cor(t, pre); if (!csub(hs[i], t)) ok = false; }
        bool r = ok && go(K, base, items, idx + 1, us, hs, cs);
        us[j] = su; hs[j] = sh; cs[j] = sc;
        if (r) return true;
    }
    return false;
}
static CS tw(const vector<CS> &l) {
    CS o, t; cz(o); cz(t);
    for (auto &a : l) for (int e = 0; e < A; e++) { t.r[e] |= o.r[e] & a.r[e]; o.r[e] |= a.r[e]; }
    return t;
}
static bool classP(const G &g, const St &l, int k) {
    int K = k + 1 - (int)l.size(); if (K < 0) K = 0;
    vector<CS> As; for (u64 x : l) As.push_back(rectW(g, x));
    CS t = tw(As);
    vector<CS> hs;
    for (auto &a : As) { CS p; for (int e = 0; e < 16; e++) p.r[e] = a.r[e] & ~t.r[e]; hs.push_back(hull(p)); }
    CS t2 = tw(hs);
    CS base; cz(base);
    vector<Item> items;
    for (size_t i = 0; i < As.size(); i++) { if (!cinter(hs[i], t2)) cor(base, As[i]); else items.push_back({As[i], hs[i]}); }
    if (K > 1) {
        vector<int> deg(items.size());
        for (size_t i = 0; i < items.size(); i++) { int d = 0; for (size_t j = 0; j < items.size(); j++) if (cinter(items[j].h, items[i].h)) d++; deg[i] = d; }
        vector<int> out;
        for (int i = (int)items.size() - 1; i >= 0; i--) { size_t p = 0; while (p < out.size() && !(deg[out[p]] < deg[i])) p++; out.insert(out.begin() + p, i); }
        vector<Item> it2; for (int i : out) it2.push_back(items[i]); items.swap(it2);
    }
    vector<CS> us(K + 1), hh(K + 1), cc(K + 1);
    for (int j = 0; j <= K; j++) { cz(us[j]); cz(hh[j]); cz(cc[j]); }
    return go(K, base, items, 0, us, hh, cc);
}
static bool cover(const G &g, const St &l) {
    CS o; cz(o);
    for (u64 x : l) cor(o, rectW(g, x));
    for (int e = 0; e < A; e++) if (((g.act1 >> e) & 1) && o.r[e] != g.act0) return false;
    return true;
}
struct VH { size_t operator()(const St &v) const { u64 h = 1469598103934665603ULL ^ v.size(); for (u64 x : v) h ^= x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2); return h; } };
static vector<unordered_map<St, bool, VH>> memo;   // index F * 64 + k
static long long expanded = 0, restrPrunes = 0;
static vector<long long> perDepth(16, 0);

static bool alive(int F, const St &l, int k);

static bool subsetAlive(int F2, const St &P, int q) {
    G g = grid(F2);
    int m = P.size();
    for (int mask = 1; mask < (1 << m); mask++) {
        int pc = __builtin_popcount(mask);
        if (pc > q + 1) continue;
        St S0;
        for (int i = 0; i < m; i++) if ((mask >> i) & 1) S0.push_back(P[i]);
        if (!cover(g, S0)) continue;
        if (alive(F2, S0, q)) return true;
    }
    return false;
}

static bool alive(int F, const St &l, int k) {
    G g = grid(F);
    u64 T = g.act1;
    if (l.size() == 1 && l[0] == T) return true;
    if (k <= 0) return false;
    if ((int)l.size() > k + 1) return false;
    if (!cover(g, l)) return false;
    if (!classP(g, l, k)) return false;
    auto &M = memo[F * 64 + k];
    auto it = M.find(l);
    if (it != M.end()) return it->second;
    int depth = __builtin_popcount(F);
    // restriction rule
    if (depth < ELIMDEPTH) {
        for (int v = 0; v < NB; v++) {
            if ((F >> v) & 1) continue;
            int F2 = F | (1 << v);
            G g2 = grid(F2);
            if (g2.act1 == 0 || g2.act0 == 0) continue;
            int c = 0; St P;
            for (u64 w : l) {
                u64 pw = w & g2.all;
                if (pw == 0 || pw == g2.all) { c++; continue; }
                if (find(P.begin(), P.end(), pw) == P.end()) P.push_back(pw);
            }
            // constants: distinct words of l that are constant (l is a set, so count each)
            if (c == 0) continue;
            sort(P.begin(), P.end());
            if (!subsetAlive(F2, P, k - c)) { restrPrunes++; M[l] = false; return false; }
        }
    }
    expanded++;
    perDepth[depth]++;
    bool res = false;
    int L = l.size();
    for (int i = 0; i < L && !res; i++)
        for (int j = i + 1; j < L && !res; j++) {
            u64 u = l[i], v = l[j];
            u64 ws[2] = {u & v, u | v};
            for (u64 w : ws) {
                if (res) break;
                if (w == 0 || w == g.all) continue;
                if (find(l.begin(), l.end(), w) != l.end()) continue;
                for (int ka = 0; ka < 2 && !res; ka++)
                    for (int kb = 0; kb < 2 && !res; kb++) {
                        if (L - 1 + ka + kb > k) continue;
                        St t; t.push_back(w);
                        for (u64 x : l) if ((ka || x != u) && (kb || x != v)) t.push_back(x);
                        sort(t.begin(), t.end());
                        if (alive(F, t, k - 1)) res = true;
                    }
            }
        }
    M[l] = res;
    return res;
}

int main(int argc, char **argv) {
    ifstream in(argv[1]);
    if (argc > 2) ELIMDEPTH = atoi(argv[2]);
    int np;
    in >> A >> B >> N >> NB >> np;
    LOW = (B == 32) ? 0xFFFFFFFFu : ((1u << B) - 1);
    base10.resize(NB);
    for (auto &x : base10) in >> x;
    memo.resize((1 << NB) * 64);
    G g = grid(0);
    auto t0 = chrono::steady_clock::now();
    bool any = false;
    for (int m = 1; m < (1 << NB); m++) {
        St s;
        for (int i = 0; i < NB; i++) if ((m >> i) & 1) s.push_back(base10[i]);
        if ((int)s.size() > N + 1 || !cover(g, s)) continue;
        sort(s.begin(), s.end());
        if (alive(0, s, N)) { any = true; printf("ALIVE root mask %d\n", m); break; }
    }
    long long ms = 0; for (auto &M : memo) ms += M.size();
    double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    printf("%s n=%d: memo %lld, expanded %lld, restriction prunes %lld, class nodes %lld, %.1fs\n",
           any ? "TARGET REACHABLE" : "CLOSED", N, ms, expanded, restrPrunes, nodes, el);
    printf("expanded by |F|:"); for (int d = 0; d < 12; d++) if (perDepth[d]) printf(" %d:%lld", d, perDepth[d]); printf("\n");
    return 0;
}
