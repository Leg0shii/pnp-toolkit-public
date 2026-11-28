// DFS WITHOUT memo and WITHOUT symmetry from both roots: counts expansions under the rule sets.
// usage: dfsK <steps> <maxK> <order 0|1> [root 9|10|0]
#include "rulesK.h"
#include <omp.h>
using namespace std;
static const u32 BASE[10]={5521457,8532035,3227782,430348,11083800,113184,902208,13501056,15731968,5689661};
static const u32 T=4095, ONES=16777215;
static inline bool dominated(u32 w,u32 d){ return ((w&4095)&~d)==0 && ((d&~w)&16773120)==0; }
static inline u32 key(u32 w){ return w^0xFFF000u; }
static int MAXK=6, ORDER=0, DOMV=0;
struct Ctx{ u64 nodes[20][8]; u64 found; u64 kids, ruleCalls[8]; };
static void rec(Ctx&c,const u32*L,int n,int s,u32 prev){
  int K=s+1-n; c.nodes[s][K>7?7:K]++;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){ u32 a=L[i],b=L[j]; bool rp=(a==prev||b==prev);
    for(int op=0;op<2;op++){ u32 w=op?(a|b):(a&b);
      if(DOMV==0){ if(dominated(w,0)||dominated(w,ONES)||dominated(w,a)||dominated(w,b)) continue; } else { bool bad=(w==0||w==ONES); for(int q=0;q<n&&!bad;q++) if(L[q]==w) bad=true; for(int q=0;q<10&&!bad;q++) if(BASE[q]==w) bad=true; if(DOMV==2) bad=false; if(DOMV==3) bad=(w==a||w==b); if(bad) continue; }
      if(ORDER && prev && !rp && !(key(w)>key(prev))) continue;
      for(int kf=0;kf<4;kf++){ int ka=kf&1,kb=kf>>1; int n2=n-1+ka+kb; if(n2>s) continue;
        u32 t[16]; int m=0; for(int k=0;k<n;k++){ if(k==i&&!ka) continue; if(k==j&&!kb) continue; t[m++]=L[k]; } t[m++]=w;
        if(n2==1){ if(w==T) c.found++; continue; }
        c.kids++;
        if(!cover(t,n2)) continue;
        if(s-1==0) continue;
        int K2=s-n2;
        if(K2<=MAXK){ c.ruleCalls[K2>7?7:K2]++; if(!ruleK(t,n2,K2)) continue; }
        rec(c,t,n2,s-1,w);
      } } }
}
int main(int argc,char**argv){
  int S0=argc>1?atoi(argv[1]):14; MAXK=argc>2?atoi(argv[2]):6; ORDER=argc>3?atoi(argv[3]):0; int root=argc>4?atoi(argv[4]):0; DOMV=argc>5?atoi(argv[5]):0;
  u64 tot=0, totK[8]={0};
  for(int r:{9,10}){ if(root&&root!=r) continue;
    Ctx c; memset(&c,0,sizeof c); rec(c,BASE,r,S0,0);
    u64 t=0, byK[8]={0}; for(int s=0;s<20;s++) for(int k=0;k<8;k++){ t+=c.nodes[s][k]; byK[k]+=c.nodes[s][k]; }
    printf("root %d: DFS nodes=%llu found=%llu children-built=%llu byK:",r,(unsigned long long)t,(unsigned long long)c.found,(unsigned long long)c.kids); for(int k=0;k<8;k++){ printf(" %llu",(unsigned long long)byK[k]); totK[k]+=byK[k]; }
    printf(" rule-calls byK:"); for(int k=0;k<8;k++) printf(" %llu",(unsigned long long)c.ruleCalls[k]); printf("\n"); tot+=t; }
  printf("TOTAL DFS nodes=%llu (maxK=%d order=%d) conflict-graphs=%llu branch-nodes=%llu sub-covers=%llu\n",(unsigned long long)tot,MAXK,ORDER,(unsigned long long)CNT_CG,(unsigned long long)CNT_NODES,(unsigned long long)CNT_SUBCOVER);
}
