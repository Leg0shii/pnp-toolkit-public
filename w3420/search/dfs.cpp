// DFS (no memo) with canonical order + full-history dominance, counts nodes.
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
static int ORDER=1;
struct Ctx{ u64 nodes[20]; u64 found; u32 hist[40]; int nh; };
static void rec(Ctx&c,u32*L,int n,int s,u32 prev){
  // L: live words (n), s steps remaining, prev: last created word (0 if none)
  c.nodes[s]++;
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
        c.hist[c.nh++]=w;
        rec(c,L2,n2,s-1,w);
        c.nh--;
      }
    }
  }
}
int main(int argc,char**argv){
  int S0=argc>1?atoi(argv[1]):14; int root=argc>2?atoi(argv[2]):10; ORDER=argc>3?atoi(argv[3]):1;
  // enumerate first two levels as tasks
  struct Task{ u32 L[16]; int n; u32 hist[40]; int nh; u32 prev; int s; };
  vector<Task> tasks;
  { Task t0; t0.n=root; for(int i=0;i<root;i++) t0.L[i]=BASE[i]; t0.nh=0; t0.hist[t0.nh++]=0; t0.hist[t0.nh++]=ONES; for(int i=0;i<10;i++) t0.hist[t0.nh++]=BASE[i]; t0.prev=0; t0.s=S0;
    vector<Task> fr{t0};
    for(int depth=0;depth<3;depth++){
      vector<Task> nx;
      for(auto&t:fr){ int n=t.n,s=t.s;
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){ u32 a=t.L[i],b=t.L[j]; bool rp=(a==t.prev||b==t.prev);
          for(int op=0;op<2;op++){ u32 w=op?(a|b):(a&b); if(ORDER&&t.prev&&!rp&&!(key(w)>key(t.prev))) continue; bool bad=false; for(int k=0;k<t.nh&&!bad;k++) if(dominated(w,t.hist[k])) bad=true; if(bad) continue;
            for(int kf=0;kf<4;kf++){ int ka=kf&1,kb=kf>>1; int n2=n-1+ka+kb; if(n2>s) continue; Task u=t; int m=0; for(int k=0;k<n;k++){ if(k==i&&!ka)continue; if(k==j&&!kb)continue; u.L[m++]=t.L[k]; } u.L[m++]=w; u.n=n2; if(n2==1) continue; if(!cover(u.L,n2)) continue; u.hist[u.nh++]=w; u.prev=w; u.s=s-1; nx.push_back(u); } } } }
      printf("depth %d: %zu tasks\n",depth+1,nx.size()); fr.swap(nx);
    }
    tasks=fr; }
  u64 tot[20]={0}; u64 found=0;
  #pragma omp parallel for schedule(dynamic,1)
  for(size_t i=0;i<tasks.size();i++){ Ctx c; memset(&c,0,sizeof c); memcpy(c.hist,tasks[i].hist,sizeof c.hist); c.nh=tasks[i].nh; rec(c,tasks[i].L,tasks[i].n,tasks[i].s,tasks[i].prev);
    #pragma omp critical
    { for(int k=0;k<20;k++) tot[k]+=c.nodes[k]; found+=c.found; } }
  u64 all=0; for(int k=19;k>=0;k--) if(tot[k]){ printf("s=%d nodes=%llu\n",k,(unsigned long long)tot[k]); all+=tot[k]; }
  printf("total=%llu found=%llu\n",(unsigned long long)all,(unsigned long long)found);
}
