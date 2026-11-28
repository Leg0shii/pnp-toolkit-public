// No-memo DFS node counts in the convention of checker/gen_dfs.py (a node = a state the DFS visits, including
// states with 0 steps left; children are tested for side condition, size and cover before the descent; the extra
// pruning rule P = class rule is evaluated AT the visited node, which is then closed without expansion).
// State-local rule sets are counted with a memo (count = number of DFS visits, as in gen_dfs.py);
// with history dominance (HIST=1) the DFS is really run.
// usage: cnt <n> <side: 0 = dominance vs base12 + live (checker mode 1), 1 = dominance vs 0, ones, operands,
//                   2 = equality vs base12 + live (checker mode 0), 3 = none> <maxK (-1 = no class rule)> <hist 0|1>
#include "rulesK.h"
#include <omp.h>
using namespace std;
static const u32 BASE[10]={113184, 430348, 902208, 3227782, 5521457, 5689661, 8532035, 11083800, 13501056, 15731968};
static const u32 T=4095, ONES=16777215;
static inline bool dominated(u32 w,u32 d){ return ((w&4095)&~d)==0 && ((d&~w)&16773120)==0; }
static int SIDE=0, MAXK=-1, HIST=0;
typedef unsigned __int128 u128;
struct Cnt{ u128 visited, expanded, ruleEvals; };
struct Key{ uint8_t k,n; u32 w[15]; bool operator==(const Key&o)const{ return k==o.k&&n==o.n&&memcmp(w,o.w,4*n)==0; } };
struct KH{ size_t operator()(const Key&x)const{ u64 h=1469598103934665603ULL^x.k^(x.n<<8); for(int i=0;i<x.n;i++){ h^=x.w[i]; h*=1099511628211ULL; h^=h>>29; } return h; } };
static unordered_map<Key,Cnt,KH> memo; static bool reached=false;
static inline bool sideOK(u32 w,u32 a,u32 b,const u32*L,int n){
  if(SIDE==0){ if(dominated(w,0)||dominated(w,ONES)) return false; for(int q=0;q<10;q++) if(dominated(w,BASE[q])) return false; for(int q=0;q<n;q++) if(dominated(w,L[q])) return false; return true; }
  if(SIDE==1) return !(dominated(w,0)||dominated(w,ONES)||dominated(w,a)||dominated(w,b));
  if(SIDE==2){ if(w==0||w==ONES) return false; for(int q=0;q<10;q++) if(w==BASE[q]) return false; for(int q=0;q<n;q++) if(w==L[q]) return false; return true; }
  return true; }
static inline bool P(const u32*L,int n,int k){ int K=k+1-n; if(MAXK<0||K>MAXK) return true; return ruleK(L,n,K); }
template<class F> static void kids(const u32*L,int n,int k,const u32*hist,int nh,F f){
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){ u32 a=L[i],b=L[j];
    for(int op=0;op<2;op++){ u32 w=op?(a|b):(a&b);
      if(!sideOK(w,a,b,L,n)) continue;
      if(HIST){ bool bad=false; for(int q=0;q<nh&&!bad;q++) if(dominated(w,hist[q])) bad=true; if(bad) continue; }
      for(int ka=0;ka<2;ka++)for(int kb=0;kb<2;kb++){ int n2=n-1+ka+kb; if(n2>k) continue;
        u32 t[16]; int m=0; for(int q=0;q<n;q++){ if(q==i&&!ka) continue; if(q==j&&!kb) continue; t[m++]=L[q]; } t[m++]=w; sort(t,t+n2);
        if(!cover(t,n2)) continue;
        f(t,n2,w); } } } }
static Cnt count(const u32*L,int n,int k){
  Key key; key.k=k; key.n=n; memcpy(key.w,L,4*n); auto it=memo.find(key); if(it!=memo.end()) return it->second;
  Cnt r{1,0,0};
  if(n==1&&L[0]==T) reached=true;
  if(k>0){ r.ruleEvals=1; if(P(L,n,k)){ r.expanded=1; kids(L,n,k,nullptr,0,[&](const u32*t,int n2,u32){ Cnt c=count(t,n2,k-1); r.visited+=c.visited; r.expanded+=c.expanded; r.ruleEvals+=c.ruleEvals; }); } }
  memo[key]=r; return r; }
struct C2{ u64 visited,expanded,ruleEvals; };
static void dfsHist(const u32*L,int n,int k,u32*hist,int nh,C2&c,int depth){
  c.visited++; if(n==1&&L[0]==T){
    #pragma omp critical
    reached=true; }
  if(k==0) return; c.ruleEvals++; if(!P(L,n,k)) return; c.expanded++;
  kids(L,n,k,hist,nh,[&](const u32*t,int n2,u32 w){ hist[nh]=w; dfsHist(t,n2,k-1,hist,nh+1,c,depth+1); }); }
static string s128(u128 x){ if(x==0) return "0"; string s; while(x){ s+=char('0'+(int)(x%10)); x/=10; } reverse(s.begin(),s.end()); return s; }
int main(int argc,char**argv){ int n=atoi(argv[1]); SIDE=atoi(argv[2]); MAXK=atoi(argv[3]); HIST=argc>4?atoi(argv[4]):0;
  u128 V=0,X=0,R=0; u64 hv=0,hx=0,hr=0;
  for(int mask=0;mask<1024;mask++){ u32 s[10]; int m=0; for(int i=0;i<10;i++) if((mask>>i)&1) s[m++]=BASE[i]; if(m>n+1||!cover(s,m)) continue;
    if(!HIST){ Cnt c=count(s,m,n); V+=c.visited; X+=c.expanded; R+=c.ruleEvals; }
    else { // collect depth-2 frontier, then parallel
      struct Job{ u32 L[16]; int n,k; u32 hist[32]; int nh; }; vector<Job> jobs; C2 top{0,0,0};
      u32 hist[32];
      // level 0 and 1 expanded serially
      function<void(const u32*,int,int,u32*,int,int)> go=[&](const u32*L,int nn,int k,u32*h,int nh,int d){
        if(d==2){ Job j; memcpy(j.L,L,4*nn); j.n=nn; j.k=k; memcpy(j.hist,h,4*nh); j.nh=nh; jobs.push_back(j); return; }
        top.visited++; if(nn==1&&L[0]==T) reached=true; if(k==0) return; top.ruleEvals++; if(!P(L,nn,k)) return; top.expanded++;
        kids(L,nn,k,h,nh,[&](const u32*t,int n2,u32 w){ h[nh]=w; go(t,n2,k-1,h,nh+1,d+1); }); };
      go(s,m,n,hist,0,0);
      u64 a=0,b=0,c=0;
      #pragma omp parallel for schedule(dynamic,1) reduction(+:a,b,c)
      for(size_t q=0;q<jobs.size();q++){ C2 cc{0,0,0}; u32 h[32]; memcpy(h,jobs[q].hist,sizeof h); dfsHist(jobs[q].L,jobs[q].n,jobs[q].k,h,jobs[q].nh,cc,2); a+=cc.visited; b+=cc.expanded; c+=cc.ruleEvals; }
      hv+=top.visited+a; hx+=top.expanded+b; hr+=top.ruleEvals+c; } }
  const char*sn[]={"dom(base12+live)","dom(0,ones,operands)","eq(base12+live)","none"};
  if(!HIST) printf("n=%d side=%s maxK=%d hist=0: visited=%s expanded=%s rule-evals=%s distinct=%zu target-reached=%d\n",n,sn[SIDE],MAXK,s128(V).c_str(),s128(X).c_str(),s128(R).c_str(),memo.size(),(int)reached);
  else printf("n=%d side=%s maxK=%d hist=1: visited=%llu expanded=%llu rule-evals=%llu target-reached=%d\n",n,sn[SIDE],MAXK,(unsigned long long)hv,(unsigned long long)hx,(unsigned long long)hr,(int)reached);
}
