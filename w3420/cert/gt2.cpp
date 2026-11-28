// Ground truth test of the class rule: plain DP (cover + size pruning only, optional operand dominance), all levels
// kept; backward pass marks the states from which the target is reachable within the budget; the rule must accept
// every such state.  usage: gt <target> <steps> <dommode 0|1> <maxstates> <base words...>
#include "rulesK.h"
#include <omp.h>
using namespace std;
struct St{ uint8_t n; u32 w[15]; bool operator==(const St&o)const{ return n==o.n && memcmp(w,o.w,4*n)==0; } };
static inline bool lessSt(const St&a,const St&b){ if(a.n!=b.n) return a.n<b.n; for(int i=0;i<a.n;i++){ if(a.w[i]!=b.w[i]) return a.w[i]<b.w[i]; } return false; }
static inline bool dominated(u32 w,u32 d){ return ((w&4095)&~d)==0 && ((d&~w)&16773120)==0; }
static u32 T; static int DOM=0;
template<class F> static void children(const St&L,int s,F f){ int n=L.n;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){ u32 a=L.w[i],b=L.w[j];
    for(int op=0;op<2;op++){ u32 w=op?(a|b):(a&b);
      if(DOM && (dominated(w,0)||dominated(w,16777215)||dominated(w,a)||dominated(w,b))) continue;
      for(int kf=0;kf<4;kf++){ int ka=kf&1,kb=kf>>1; int n2=n-1+ka+kb; if(n2>s) continue;
        St t; memset(&t,0,sizeof t); t.n=n2; int m=0; for(int k=0;k<n;k++){ if(k==i&&!ka) continue; if(k==j&&!kb) continue; t.w[m++]=L.w[k]; } t.w[m++]=w;
        if(n2==1){ if(w==T) f(t,true); continue; }
        sort(t.w,t.w+n2); bool dup=false; for(int k=1;k<n2;k++) if(t.w[k]==t.w[k-1]) dup=true; if(dup) continue;   // states are sets
        if(!cover(t.w,n2)) continue;
        if(s-1==0) continue;
        f(t,false); } } } }
int main(int argc,char**argv){
  T=atoi(argv[1]); int S0=atoi(argv[2]); DOM=atoi(argv[3]); size_t cap=atoll(argv[4]); vector<u32> base; for(int i=5;i<argc;i++) base.push_back(atoi(argv[i]));
  GR=T&0xFFF; GC=(~(T>>12))&0xFFF;
  vector<vector<St>> lev(S0+1);
  int nb=base.size();
  for(int mask=1;mask<(1<<nb);mask++){ St r; memset(&r,0,sizeof r); int n=0; for(int i=0;i<nb;i++) if((mask>>i)&1) r.w[n++]=base[i]; r.n=n; if(n<2||n>S0+1) continue; sort(r.w,r.w+n); if(!cover(r.w,n)) continue; lev[S0].push_back(r); }
  sort(lev[S0].begin(),lev[S0].end(),lessSt);
  bool reach=false;
  for(int s=S0;s>=2;s--){
    int NT=omp_get_max_threads(); vector<vector<St>> outs(NT);
    #pragma omp parallel for schedule(dynamic,256)
    for(size_t i=0;i<lev[s].size();i++){ auto&o=outs[omp_get_thread_num()]; children(lev[s][i],s,[&](const St&t,bool fin){ if(!fin) o.push_back(t); }); if(o.size()>4000000){ sort(o.begin(),o.end(),lessSt); o.erase(unique(o.begin(),o.end()),o.end()); } }
    vector<St>&nx=lev[s-1]; for(auto&o:outs){ nx.insert(nx.end(),o.begin(),o.end()); vector<St>().swap(o); }
    sort(nx.begin(),nx.end(),lessSt); nx.erase(unique(nx.begin(),nx.end()),nx.end());
    if(nx.size()>cap){ printf("cap exceeded at level %d (%zu)\n",s-1,nx.size()); return 3; }
  }
  // backward
  vector<vector<St>> feas(S0+1); size_t nfeas=0, ntot=0; u64 viol=0, byK[10]={0}, rejAll=0, infeasAll=0;
  for(int s=1;s<=S0;s++){
    vector<char> mark(lev[s].size(),0);
    #pragma omp parallel for schedule(dynamic,256)
    for(size_t i=0;i<lev[s].size();i++){ bool ok=false; children(lev[s][i],s,[&](const St&t,bool fin){ if(ok) return; if(fin){ ok=true; return; } if(s-1>=1 && binary_search(feas[s-1].begin(),feas[s-1].end(),t,lessSt)) ok=true; }); mark[i]=ok; }
    for(size_t i=0;i<lev[s].size();i++) if(mark[i]) feas[s].push_back(lev[s][i]);
    ntot+=lev[s].size(); nfeas+=feas[s].size(); fprintf(stderr,"level %d: %zu states, %zu feasible\n",s,lev[s].size(),feas[s].size());
    for(auto&x:feas[s]){ int K=s+1-x.n; if(K>8) continue; byK[K]++; if(!ruleK(x.w,x.n,K)){ viol++; if(viol<4){ printf("VIOLATION s=%d K=%d:",s,K); for(int i=0;i<x.n;i++) printf(" %u",x.w[i]); printf("\n"); } } }
    // power statistic on a sample of infeasible states
    if(getenv("GT_SAMPLE")) for(size_t i=0;i<lev[s].size();i+=97) if(!mark[i]){ int K=s+1-lev[s][i].n; if(K>8) continue; infeasAll++; if(!ruleK(lev[s][i].w,lev[s][i].n,K)) rejAll++; }
    if(s==S0 && !feas[s].empty()) reach=true;
  }
  printf("target %u steps %d dom %d: states %zu feasible %zu (root feasible: %d) feasible by K:",T,S0,DOM,ntot,nfeas,(int)reach); for(int k=0;k<8;k++) printf(" %llu",(unsigned long long)byK[k]);
  printf(" ; rule rejects %llu of %llu sampled infeasible states; VIOLATIONS=%llu\n",(unsigned long long)rejAll,(unsigned long long)infeasAll,(unsigned long long)viol);
  return viol?1:0;
}
