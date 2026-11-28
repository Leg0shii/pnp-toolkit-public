// DFS (no memo) with canonical order + full-history dominance + tight-state rectangle test; counts nodes by K.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef uint32_t u32; typedef uint64_t u64;
static const u32 BASE[10]={5521457,8532035,3227782,430348,11083800,113184,902208,13501056,15731968,5689661};
static const u32 T=4095, ONES=16777215;
static inline bool dominated(u32 w,u32 d){ return ((w&4095)&~d)==0 && ((d&~w)&16773120)==0; }
static inline bool cover(const u32*L,int n){
  for(int e=0;e<12;e++){ u32 acc=0xFFF; for(int i=0;i<n;i++) if((L[i]>>e)&1) acc&=(L[i]>>12); if(acc) return false; }
  return true; }
static inline u32 key(u32 w){ return w^0xFFF000u; }
static int ORDER=1, TEST=1;
// tight test: returns true if state may still be feasible
static bool tightOK0(const u32*L,int n){
  uint16_t av[16][12];
  for(int i=0;i<n;i++){ u32 c=(~(L[i]>>12))&0xFFF; for(int e=0;e<12;e++) av[i][e]=((L[i]>>e)&1)?c:0; }
  for(int iter=0;iter<20;iter++){
    bool changed=false;
    uint16_t once[12], twice[12];
    for(int e=0;e<12;e++){ uint16_t o=0,t=0; for(int i=0;i<n;i++){ t|=o&av[i][e]; o|=av[i][e]; } if(o!=0xFFF) return false; once[e]=o; twice[e]=t; }
    for(int i=0;i<n;i++){
      uint16_t rows=0, cols=0;
      for(int e=0;e<12;e++){ uint16_t p=av[i][e]&~twice[e]; if(p){ rows|=1<<e; cols|=p; } }
      if(!rows) continue;
      for(int e=0;e<12;e++) if((rows>>e)&1){ if((av[i][e]&cols)!=cols) return false; }
      for(int j=0;j<n;j++) if(j!=i) for(int e=0;e<12;e++) if((rows>>e)&1){ if(av[j][e]&cols){ av[j][e]&=~cols; changed=true; } }
    }
    if(!changed) break;
  }
  return true;
}

static int ROUNDS=1; static unsigned long long CALLS=0, RSUM=0;
// Jacobi variant = exactly the Lean test avOK: per round: cover; twice; private hulls; hull inside av; hulls pairwise
// disjoint; av_i := (av_i & ~O) | h_i.  After ROUNDS rounds a final cover check.  EARLY=1: stop when nothing changed.
static int EARLY=1; static int VAR=7;
static bool jacOK(const u32*L,int n){
  uint16_t av[16][12], h[16][12];
  for(int i=0;i<n;i++){ u32 c=(~(L[i]>>12))&0xFFF; for(int e=0;e<12;e++) av[i][e]=((L[i]>>e)&1)?c:0; }
  for(int iter=0;iter<=ROUNDS;iter++){
    uint16_t twice[12];
    for(int e=0;e<12;e++){ uint16_t o=0,t=0; for(int i=0;i<n;i++){ t|=o&av[i][e]; o|=av[i][e]; } if(o!=0xFFF) return false; twice[e]=t; }
    if(iter==ROUNDS) break;
    uint16_t O[12]; for(int e=0;e<12;e++) O[e]=0;
    for(int i=0;i<n;i++){
      uint16_t rows=0, cols=0;
      for(int e=0;e<12;e++){ uint16_t p=av[i][e]&~twice[e]; if(p){ rows|=1<<e; cols|=p; } }
      for(int e=0;e<12;e++){ h[i][e]=((rows>>e)&1)?cols:0; if((VAR&1)&&(h[i][e]&~av[i][e])) return false; if((VAR&2)&&(O[e]&h[i][e])) return false; }
      for(int e=0;e<12;e++) O[e]|=h[i][e];
    }
    bool changed=false; if(!(VAR&4)) break;
    for(int i=0;i<n;i++) for(int e=0;e<12;e++){ uint16_t a=(av[i][e]&~O[e])|h[i][e]; if(a!=av[i][e]){ changed=true; av[i][e]=a; } }
    if(EARLY&&!changed) break;
  }
  return true;
}
static unsigned long long DUMP=0, DCNT=0;
static bool tightOK(const u32*L,int n){
  if(DUMP){ DCNT++; bool keep=false; int sv=VAR, sr=ROUNDS; VAR=3; ROUNDS=1; bool a=jacOK(L,n); VAR=7; ROUNDS=3; bool b=jacOK(L,n); VAR=sv; ROUNDS=sr; bool c=tightOK0(L,n);
    if(a||b||c||DCNT%DUMP==0){ u32 S[16]; memcpy(S,L,n*4); sort(S,S+n); printf("ST %d %d %d",(int)a,(int)b,(int)c); for(int i=0;i<n;i++) printf(" %u",S[i]); printf("\n"); } }
  if(TEST==2) return jacOK(L,n); return tightOK0(L,n); }
struct Ctx{ u64 nodes[20][8]; u64 killed[20]; u64 found; u32 hist[40]; int nh; };
static void rec(Ctx&c,u32*L,int n,int s,u32 prev){
  int K=s+1-n; c.nodes[s][K>7?7:K]++;
  if(s==0) return;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
    u32 a=L[i],b=L[j];
    bool readsPrev = (a==prev||b==prev);
    for(int op=0;op<2;op++){
      u32 w= op?(a|b):(a&b);
      if(ORDER && prev && !readsPrev && !(key(w)>key(prev))) continue;
      bool bad=false;
      for(int k=0;k<c.nh&&!bad;k++) if(dominated(w,c.hist[k])) bad=true;
      if(bad) continue;
      for(int kf=0;kf<4;kf++){
        int ka=kf&1,kb=kf>>1; int n2=n-1+ka+kb; if(n2>s) continue;
        u32 L2[16]; int m=0; for(int k=0;k<n;k++){ if(k==i&&!ka)continue; if(k==j&&!kb)continue; L2[m++]=L[k]; } L2[m++]=w;
        if(n2==1){ if(w==T){ c.found++; } continue; }
        if(!cover(L2,n2)) continue;
        if(TEST && n2==s){ if(!tightOK(L2,n2)){ c.killed[s-1]++; continue; } }
        c.hist[c.nh++]=w;
        rec(c,L2,n2,s-1,w);
        c.nh--;
      }
    }
  }
}
int main(int argc,char**argv){
  int S0=argc>1?atoi(argv[1]):14; int root=argc>2?atoi(argv[2]):10; ORDER=argc>3?atoi(argv[3]):1; TEST=argc>4?atoi(argv[4]):1; ROUNDS=argc>5?atoi(argv[5]):1; EARLY=argc>6?atoi(argv[6]):1; VAR=argc>7?atoi(argv[7]):7; DUMP=argc>8?atoll(argv[8]):0;
  struct Task{ u32 L[16]; int n; u32 hist[40]; int nh; u32 prev; int s; };
  vector<Task> tasks; u64 pre[20][8]; memset(pre,0,sizeof pre);
  { Task t0; t0.n=root; for(int i=0;i<root;i++) t0.L[i]=BASE[i]; t0.nh=0; t0.hist[t0.nh++]=0; t0.hist[t0.nh++]=ONES; for(int i=0;i<10;i++) t0.hist[t0.nh++]=BASE[i]; t0.prev=0; t0.s=S0;
    vector<Task> fr{t0};
    for(int depth=0;depth<2;depth++){
      vector<Task> nx;
      for(auto&t:fr){ int n=t.n,s=t.s; int K=s+1-n; pre[s][K>7?7:K]++;
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){ u32 a=t.L[i],b=t.L[j]; bool rp=(a==t.prev||b==t.prev);
          for(int op=0;op<2;op++){ u32 w=op?(a|b):(a&b); if(ORDER&&t.prev&&!rp&&!(key(w)>key(t.prev))) continue; bool bad=false; for(int k=0;k<t.nh&&!bad;k++) if(dominated(w,t.hist[k])) bad=true; if(bad) continue;
            for(int kf=0;kf<4;kf++){ int ka=kf&1,kb=kf>>1; int n2=n-1+ka+kb; if(n2>s) continue; Task u=t; int m=0; for(int k=0;k<n;k++){ if(k==i&&!ka)continue; if(k==j&&!kb)continue; u.L[m++]=t.L[k]; } u.L[m++]=w; u.n=n2; if(n2==1) continue; if(!cover(u.L,n2)) continue; if(TEST&&n2==s&&!tightOK(u.L,n2)) continue; u.hist[u.nh++]=w; u.prev=w; u.s=s-1; nx.push_back(u); } } } }
      fr.swap(nx);
    }
    tasks=fr; }
  u64 tot[20][8]; memset(tot,0,sizeof tot); u64 kil[20]={0}; u64 found=0;
  #pragma omp parallel for schedule(dynamic,1)
  for(size_t i=0;i<tasks.size();i++){ Ctx c; memset(&c,0,sizeof c); memcpy(c.hist,tasks[i].hist,sizeof c.hist); c.nh=tasks[i].nh; rec(c,tasks[i].L,tasks[i].n,tasks[i].s,tasks[i].prev);
    #pragma omp critical
    { for(int k=0;k<20;k++){ for(int q=0;q<8;q++) tot[k][q]+=c.nodes[k][q]; kil[k]+=c.killed[k]; } found+=c.found; } }
  u64 all=0, nont=0; for(int k=19;k>=0;k--){ u64 r=0; for(int q=0;q<8;q++){ tot[k][q]+=pre[k][q]; r+=tot[k][q]; } if(r||kil[k]){ printf("s=%d nodes=%llu  byK:",k,(unsigned long long)r); for(int q=0;q<8;q++) printf(" %llu",(unsigned long long)tot[k][q]); printf("  tight-killed-on-entry=%llu\n",(unsigned long long)kil[k]); all+=r; nont+=r-tot[k][0]; } }
  printf("total=%llu nontight=%llu found=%llu\n",(unsigned long long)all,(unsigned long long)nont,(unsigned long long)found);
}
