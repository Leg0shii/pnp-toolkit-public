// C++ port of pnpgen/rule.py (class rule classP) + pnpgen/search.py (Search.table) for grids up to
// 16 one-rows x 32 zero-rows.  Exploration tool: decides whether the layered table closes and how big it is.
//   ./cs inst.txt [cap] [dumpfile]
// inst.txt: "A B n nbase nperms" / base words / perms (row permutations, statement layout).
// Output: per level the number of canonical states; with dumpfile, the levels as text (k: w1,w2,...).
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef unsigned long long u64;
typedef uint32_t u32;

static thread_local int A;
static thread_local u32 LOW;
static int B, N, GA;
static u32 GLOW;
#include <immintrin.h>
static u64 ONES, TARGET;

struct CS {  // cell set: row e (one-row) -> mask of zero-rows
    u32 r[16];
};
static inline void cz(CS &c) { memset(c.r, 0, sizeof c.r); }
static inline bool cempty(const CS &c) {
    u32 o = 0;
    for (int e = 0; e < A; e++) o |= c.r[e];
    return o == 0;
}
static inline bool cinter(const CS &a, const CS &b) {
    for (int e = 0; e < A; e++)
        if (a.r[e] & b.r[e]) return true;
    return false;
}
static inline bool csub(const CS &a, const CS &b) {  // a subset of b
    for (int e = 0; e < A; e++)
        if (a.r[e] & ~b.r[e]) return false;
    return true;
}
static inline void cor(CS &a, const CS &b) {
    for (int e = 0; e < A; e++) a.r[e] |= b.r[e];
}
static inline CS rectW(u64 x) {
    CS c;
    u32 J = (u32)((x >> A) ^ LOW) & LOW;
    for (int e = 0; e < 16; e++) c.r[e] = (e < A && ((x >> e) & 1)) ? J : 0;
    return c;
}
static inline CS hull(const CS &p) {
    u32 cols = 0;
    for (int e = 0; e < A; e++) cols |= p.r[e];
    CS h;
    for (int e = 0; e < 16; e++) h.r[e] = (e < A && p.r[e]) ? cols : 0;
    return h;
}
static inline bool cfull(const CS &c) {
    for (int e = 0; e < A; e++)
        if (c.r[e] != LOW) return false;
    return true;
}

struct Item {
    CS a, h;
};

static thread_local long long nodes_tl = 0;

static bool go(int K, const CS &base, const vector<Item> &items, size_t idx, vector<CS> &us, vector<CS> &hs,
               vector<CS> &cs) {
    if (idx == items.size()) return true;
    const Item &it = items[idx];
    CS bc = base;
    for (size_t q = idx + 1; q < items.size(); q++) cor(bc, items[q].a);
    for (int j = 0; j <= K; j++) {
        if (cinter(us[j], it.h)) continue;
        nodes_tl++;
        CS su = us[j], sh = hs[j], sc = cs[j];
        cor(us[j], it.h);
        hs[j] = hull(us[j]);
        cor(cs[j], it.a);
        // chk
        bool ok = true;
        CS pre;
        cz(pre);
        for (int i = 1; i <= K && ok; i++) {
            cor(pre, cs[i]);
            CS t = bc;
            cor(t, pre);
            if (!csub(hs[i], t)) ok = false;
        }
        if (ok && go(K, base, items, idx + 1, us, hs, cs)) {
            us[j] = su; hs[j] = sh; cs[j] = sc;
            return true;
        }
        us[j] = su; hs[j] = sh; cs[j] = sc;
    }
    return false;
}

static CS tw(const vector<CS> &l) {
    CS o, t;
    cz(o); cz(t);
    for (auto &a : l)
        for (int e = 0; e < A; e++) {
            t.r[e] |= o.r[e] & a.r[e];
            o.r[e] |= a.r[e];
        }
    return t;
}

// true = passes (cannot be pruned)
static bool classP(const vector<u64> &l, int k) {
    int K = k + 1 - (int)l.size();
    if (K < 0) K = 0;
    vector<CS> As;
    for (u64 x : l) As.push_back(rectW(x));
    CS t = tw(As);
    vector<CS> hs;
    for (auto &a : As) {
        CS p;
        for (int e = 0; e < 16; e++) p.r[e] = a.r[e] & ~t.r[e];
        hs.push_back(hull(p));
    }
    CS t2 = tw(hs);
    CS base;
    cz(base);
    vector<Item> items;
    for (size_t i = 0; i < As.size(); i++) {
        if (!cinter(hs[i], t2)) cor(base, As[i]);
        else items.push_back({As[i], hs[i]});
    }
    if (K > 1) {
        // sortD: stable by decreasing degree, ties in reversed original order (as in python)
        vector<int> deg(items.size());
        for (size_t i = 0; i < items.size(); i++) {
            int d = 0;
            for (size_t j = 0; j < items.size(); j++)
                if (cinter(items[j].h, items[i].h)) d++;
            deg[i] = d;
        }
        vector<int> out;
        for (int i = (int)items.size() - 1; i >= 0; i--) {
            size_t p = 0;
            while (p < out.size() && !(deg[out[p]] < deg[i])) p++;
            out.insert(out.begin() + p, i);
        }
        vector<Item> it2;
        for (int i : out) it2.push_back(items[i]);
        items.swap(it2);
    }
    vector<CS> us(K + 1), hh(K + 1), cc(K + 1);
    for (int j = 0; j <= K; j++) { cz(us[j]); cz(hh[j]); cz(cc[j]); }
    return go(K, base, items, 0, us, hh, cc);
}

static bool cover(const vector<u64> &l) {
    CS o;
    cz(o);
    for (u64 x : l) cor(o, rectW(x));
    return cfull(o);
}

typedef vector<u64> St;
struct VH {
    size_t operator()(const St &v) const {
        u64 h = 1469598103934665603ULL ^ v.size();
        for (u64 x : v) { h ^= x + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2); }
        return h;
    }
};

static vector<vector<int>> perms;
static u64 applyp(const vector<int> &p, u64 w) {
    u64 r = 0;
    for (int i = 0; i < A + B; i++)
        if ((w >> i) & 1) r |= 1ULL << p[i];
    return r;
}
static St canon(const St &t) {
    St best = t;
    for (auto &p : perms) {
        St s;
        for (u64 x : t) s.push_back(applyp(p, x));
        sort(s.begin(), s.end());
        if (s < best) best = s;
    }
    return best;
}


static set<u64> base12;
static int TF = 1, ABV = 0;
static inline bool belowF(u64 w) { return (w >> GA) == 0; }
static inline bool aboveF(u64 w) { return (w & TARGET) == TARGET; }

// children of l with k steps left; each child comes with its cost (1 or 2)
static void children(const St &l, int k, vector<pair<int, St>> &out) {
    int L = l.size();
    u64 acc = 0; bool hasAcc = false;
    if (TF) for (u64 x : l) if (belowF(x)) { acc = x; hasAcc = true; }
    for (int i = 0; i < L; i++)
        for (int j = i + 1; j < L; j++) {
            u64 u = l[i], v = l[j];
            if (TF && (belowF(u) || belowF(v))) continue;       // below-F words are only merged by the chain
            for (int op = 0; op < 2; op++) {
                u64 w = op ? (u | v) : (u & v);
                if (base12.count(w)) continue;
                if (find(l.begin(), l.end(), w) != l.end()) continue;
                if (ABV && op == 1 && (aboveF(u) || aboveF(v))) continue;   // above-F words are never OR-ed
                int cost = 1;
                u64 neww = w;
                bool top = TF && belowF(w);
                if (top) {
                    if (hasAcc) {
                        if ((w & ~acc) == 0) continue;           // adds nothing
                        if ((acc & ~w) == 0) continue;           // acc was useless (not least)
                        neww = acc | w; cost = 2;
                    }
                }
                for (int ka = 0; ka < 2; ka++)
                    for (int kb = 0; kb < 2; kb++) {
                        if (ABV && ((ka && aboveF(u)) || (kb && aboveF(v)))) continue;
                        int nl = L - 2 + ka + kb + 1 - ((top && hasAcc) ? 1 : 0);
                        if (nl > (k - cost) + 1) continue;
                        if (k - cost < 0) continue;
                        St t;
                        t.push_back(neww);
                        for (u64 x : l) {
                            if (top && hasAcc && x == acc) continue;
                            if ((ka || x != u) && (kb || x != v)) t.push_back(x);
                        }
                        sort(t.begin(), t.end());
                        if (!cover(t)) continue;
                        out.push_back({cost, t});
                    }
            }
        }
}

int main(int argc, char **argv) {
    ifstream in(argv[1]);
    long long cap = argc > 2 ? atoll(argv[2]) : -1;
    int nb, np;
    in >> GA >> B >> N >> nb >> np;
    A = GA;
    if (getenv("TF")) TF = atoi(getenv("TF"));
    if (getenv("ABV")) ABV = atoi(getenv("ABV"));
    if (getenv("KK")) N = atoi(getenv("KK"));
    LOW = (B == 32) ? 0xFFFFFFFFu : ((1u << B) - 1);
    GLOW = LOW;
    ONES = (A + B == 64) ? ~0ULL : ((1ULL << (A + B)) - 1);
    TARGET = (1ULL << A) - 1;
    vector<u64> base10(nb);
    for (auto &x : base10) in >> x;
    base12.insert(0);
    base12.insert(ONES);
    for (u64 x : base10) base12.insert(x);
    int n = N;
    vector<unordered_set<St, VH>> levels(n + 2);
    for (int m = 0; m < (1 << nb); m++) {
        St s;
        for (int i = 0; i < nb; i++)
            if ((m >> i) & 1) s.push_back(base10[i]);
        if ((int)s.size() > n + 1 || !cover(s)) continue;
        sort(s.begin(), s.end());
        levels[n].insert(s);
    }
    auto t0 = chrono::steady_clock::now();
    long long totalnodes = 0, calls = 0;
    for (int k = n; k >= 1; k--) {
        vector<St> cur(levels[k].begin(), levels[k].end());
        sort(cur.begin(), cur.end());
        bool reached = false;
        int nth = omp_get_max_threads();
        vector<vector<pair<int, St>>> kids(nth);
#pragma omp parallel for schedule(dynamic, 1)
        for (size_t s = 0; s < cur.size(); s++) {
            A = GA; LOW = GLOW;
            int tid = omp_get_thread_num();
            vector<pair<int, St>> ch;
            children(cur[s], k, ch);
            for (auto &t : ch) {
                if (t.second.size() == 1 && t.second[0] == TARGET) {
#pragma omp critical
                    {
                        reached = true;
                        fprintf(stderr, "TARGET REACHED from a state with %d steps left:", k);
                        for (u64 x : cur[s]) fprintf(stderr, " %llu", x);
                        fprintf(stderr, "\n");
                    }
                }
                if (k - t.first == 0) continue;
                kids[tid].push_back(t);
            }
        }
        if (reached) { printf("TARGET REACHED at level %d\n", k); return 2; }
        for (int c = 1; c <= 2; c++) {
            unordered_set<St, VH> uk;
            for (auto &v : kids) for (auto &t : v) if (t.first == c && !levels[k - c].count(t.second)) uk.insert(t.second);
            vector<St> ukv(uk.begin(), uk.end());
            uk.clear();
            vector<char> res(ukv.size());
            vector<long long> nodev(nth, 0);
#pragma omp parallel for schedule(dynamic, 16)
            for (size_t q = 0; q < ukv.size(); q++) {
                A = GA; LOW = GLOW;
                long long n0 = nodes_tl;
                res[q] = classP(ukv[q], k - c);
                nodev[omp_get_thread_num()] += nodes_tl - n0;
            }
            calls += ukv.size();
            for (size_t q = 0; q < ukv.size(); q++)
                if (res[q]) levels[k - c].insert(ukv[q]);
            for (int q = 0; q < nth; q++) totalnodes += nodev[q];
        }
        double el = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        printf("level %d states %zu -> level %d states %zu  (rule calls %lld, nodes %lld) %.0fs\n", k,
               levels[k].size(), k - 1, levels[k - 1].size(), calls, totalnodes, el);
        fflush(stdout);
        if (cap >= 0 && (long long)levels[k - 1].size() > cap) { printf("CAP\n"); return 3; }
    }
    long long tot = 0;
    printf("CLOSED: states per level (k=%d..1):", n);
    for (int k = n; k >= 1; k--) { printf(" %zu", levels[k].size()); tot += levels[k].size(); }
    printf("  total %lld\n", tot);
    if (argc > 3) {
        FILE *f = fopen(argv[3], "w");
        for (int k = n; k >= 1; k--)
            for (auto &s : levels[k]) {
                fprintf(f, "%d:", k);
                for (size_t i = 0; i < s.size(); i++) fprintf(f, "%s%llu", i ? "," : "", s[i]);
                fprintf(f, "\n");
            }
        fclose(f);
    }
    return 0;
}
