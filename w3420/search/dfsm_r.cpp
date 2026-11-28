// Multiplicity-first DFS: every leaf copy is read exactly once; K = extra reads reserved for FUTURE gates.
// Tests: cover; K==0: iterated rectangle test; K==1: bipartite conflict test.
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
static int ORDER=1, TEST=1, CG=1;
static bool tightOK(const u32*L,int n){
  uint16_t av[32][12];
  for(int i=0;i<n;i++){ u32 c=(~(L[i]>>12))&0xFFF; for(int e=0;e<12;e++) av[i][e]=((L[i]>>e)&1)?c:0; }
  for(int iter=0;iter<30;iter++){
    bool changed=false; uint16_t twice[12];
    for(int e=0;e<12;e++){ uint16_t o=0,t=0; for(int i=0;i<n;i++){ t|=o&av[i][e]; o|=av[i][e]; } if(o!=0xFFF) return false; twice[e]=t; }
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
static bool bipOK(const u32*L,int n){
  uint16_t av[32][12];
  for(int i=0;i<n;i++){ u32 c=(~(L[i]>>12))&0xFFF; for(int e=0;e<12;e++) av[i][e]=((L[i]>>e)&1)?c:0; }
  uint16_t twice[12];
  for(int e=0;e<12;e++){ uint16_t o=0,t=0; for(int i=0;i<n;i++){ t|=o&av[i][e]; o|=av[i][e]; } if(o!=0xFFF) return false; twice[e]=t; }
  uint16_t rows[32],cols[32];
  for(int i=0;i<n;i++){ rows[i]=0; cols[i]=0; for(int e=0;e<12;e++){ uint16_t p=av[i][e]&~twice[e]; if(p){ rows[i]|=1<<e; cols[i]|=p; } } }
  u32 adj[32]; for(int i=0;i<n;i++) adj[i]=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if((rows[i]&rows[j])&&(cols[i]&cols[j])){ adj[i]|=1u<<j; adj[j]|=1u<<i; }
  int col[32]; for(int i=0;i<n;i++) col[i]=-1;
  for(int st=0;st<n;st++) if(col[st]<0){ col[st]=0; int stack[32],sp=0; stack[sp++]=st; while(sp){ int v=stack[--sp]; for(int u=0;u<n;u++) if((adj[v]>>u)&1){ if(col[u]<0){ col[u]=1-col[v]; stack[sp++]=u; } else if(col[u]==col[v]) return false; } } }
  return true;
}
struct Ctx{ u64 nodes[20][8]; u64 found; u32 hist[48]; int nh; };
static bool nodeOK(const u32*M,int n,int K){
  if(!cover(M,n)) return false;
  if(TEST && K==0) return tightOK(M,n);
  if(CG && K==1) return bipOK(M,n);
  return true;
}
// M: multiset (sorted not required), n copies, K future keeps, s steps remaining (exact). invariant n == s+1-K
static void rec(Ctx&c,u32*M,int n,int K,int s,u32 prev){
  c.nodes[s][K>7?7:K]++;
  if(s==0) return;
  // distinct words
  for(int i=0;i<n;i++){ bool dupi=false; for(int k=0;k<i;k++) if(M[k]==M[i]) dupi=true; if(dupi) continue;
   for(int j=i+1;j<n;j++){ if(M[j]==M[i]) continue; bool dupj=false; for(int k=0;k<j;k++) if(M[k]==M[j]) dupj=true; if(dupj) continue;
    u32 a=M[i],b=M[j]; bool readsPrev=(a==prev||b==prev);
    for(int op=0;op<2;op++){
      u32 w=op?(a|b):(a&b);
      if(ORDER && prev && !readsPrev && !(key(w)>key(prev))) continue;
      bool bad=false; for(int k=0;k<c.nh&&!bad;k++) if(dominated(w,c.hist[k])) bad=true;
      if(bad) continue;
      for(int r=1;r<=1+K;r++){
        int n2=n-2+r, K2=K-(r-1), s2=s-1;
        if(s2==0){ if(n2==1 && w==T) c.found++; continue; }
        if(n2<2) continue;
        u32 M2[32]; int m=0; for(int k=0;k<n;k++){ if(k==i||k==j) continue; M2[m++]=M[k]; } for(int q=0;q<r;q++) M2[m++]=w;
        if(!nodeOK(M2,n2,K2)) continue;
        c.hist[c.nh++]=w; rec(c,M2,n2,K2,s2,w); c.nh--;
      }
    }
   }
  }
}
int main(int argc,char**argv){
  int N=argc>1?atoi(argv[1]):14; int root=argc>2?atoi(argv[2]):10; ORDER=argc>3?atoi(argv[3]):1; TEST=argc>4?atoi(argv[4]):1; CG=argc>5?atoi(argv[5]):1;
  int Ktot=N+1-root; if(Ktot<0){ printf("no roots\n"); return 0; }
  // enumerate root multisets
  struct Root{ u32 M[32]; int n; int K; };
  vector<Root> roots; vector<int> ex(root,0);
  function<void(int,int)> gen=[&](int pos,int left){
    if(pos==root){ Root r; r.n=0; for(int i=0;i<root;i++) for(int q=0;q<=ex[i];q++) r.M[r.n++]=BASE[i]; r.K=left; roots.push_back(r); return; }
    for(int e=0;e<=left;e++){ ex[pos]=e; gen(pos+1,left-e); } ex[pos]=0; };
  gen(0,Ktot);
  u64 rootsOK[8]={0}, rootsAll[8]={0};
  vector<Root> live;
  for(auto&r:roots){ rootsAll[r.K>7?7:r.K]++; if(nodeOK(r.M,r.n,r.K)){ rootsOK[r.K>7?7:r.K]++; live.push_back(r);} }
  printf("N=%d root=%d Ktot=%d roots=%zu surviving=%zu  byK(all/ok):",N,root,Ktot,roots.size(),live.size()); for(int k=0;k<8;k++) printf(" %llu/%llu",(unsigned long long)rootsAll[k],(unsigned long long)rootsOK[k]); printf("\n");
  u64 tot[20][8]; memset(tot,0,sizeof tot); u64 found=0;
  #pragma omp parallel for schedule(dynamic,1)
  for(size_t i=0;i<live.size();i++){ Ctx c; memset(&c,0,sizeof c); c.nh=0; c.hist[c.nh++]=0; c.hist[c.nh++]=ONES; for(int q=0;q<10;q++) c.hist[c.nh++]=BASE[q];
    rec(c,live[i].M,live[i].n,live[i].K,N,0);
    #pragma omp critical
    { { u64 t=0; for(int k=0;k<20;k++) for(int q=0;q<8;q++) t+=c.nodes[k][q]; printf("ROOT K=%d nodes=%llu M:",live[i].K,(unsigned long long)t); for(int q=0;q<live[i].n;q++) printf(" %u",live[i].M[q]); printf("\n"); } for(int k=0;k<20;k++) for(int q=0;q<8;q++) tot[k][q]+=c.nodes[k][q]; found+=c.found; } }
  u64 all=0; for(int k=19;k>=0;k--){ u64 r=0; for(int q=0;q<8;q++) r+=tot[k][q]; if(r){ printf("s=%d nodes=%llu byK:",k,(unsigned long long)r); for(int q=0;q<8;q++) printf(" %llu",(unsigned long long)tot[k][q]); printf("\n"); all+=r; } }
  printf("total=%llu found=%llu\n",(unsigned long long)all,(unsigned long long)found);
}
