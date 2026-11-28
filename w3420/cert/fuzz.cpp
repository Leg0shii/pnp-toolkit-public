// Fuzz test of the rules: random AND/OR DAGs; every state along an execution of the DAG is feasible, so
// the rule for its number K of future extra reads must accept it.
#include "rules.h"
using namespace std;
static const u32 BASE[10]={5521457,8532035,3227782,430348,11083800,113184,902208,13501056,15731968,5689661};
int main(int argc,char**argv){
  u64 seed=argc>1?atoll(argv[1]):1; int iters=argc>2?atoi(argv[2]):100000; int randbase=argc>3?atoi(argv[3]):0;
  mt19937_64 rng(seed); u64 nstates[4]={0}, bad=0, used=0, sharedGate=0;
  for(int it=0;it<iters;it++){
    int nb=6+rng()%5; u32 words[40]; int nw=0;
    if(randbase){ for(int i=0;i<nb;i++) words[nw++]=rng()&0xFFFFFF; } else { int perm[10]; iota(perm,perm+10,0); shuffle(perm,perm+10,rng); for(int i=0;i<nb;i++) words[nw++]=BASE[perm[i]]; }
    int ng=4+rng()%9; int opa[40],opb[40];
    for(int g=0;g<ng;g++){ int a,b; int tries=0;
      do{ a=rng()%nw; if(rng()%3==0 && nw>nb) a=nb+rng()%(nw-nb); b=rng()%nw; if(rng()%2 && nw>nb) b=nw-1; tries++; }while(a==b&&tries<50);
      if(a==b) break; u32 w=(rng()&1)?(words[a]|words[b]):(words[a]&words[b]); opa[nw]=a; opb[nw]=b; words[nw++]=w; }
    if(nw<=nb) continue;
    // distinct words, needed closure from the last gate
    bool dup=false; for(int i=0;i<nw&&!dup;i++) for(int j=i+1;j<nw;j++) if(words[i]==words[j]){ dup=true; break; }
    if(dup) continue;
    int out=nw-1; vector<int> need(nw,0), reads(nw,0); need[out]=1;
    for(int g=nw-1;g>=nb;g--) if(need[g]){ need[opa[g]]=1; need[opb[g]]=1; reads[opa[g]]++; reads[opb[g]]++; }
    u32 T=words[out]; uint16_t gr=T&0xFFF, gc=(~(T>>12))&0xFFF; if(!gr||!gc) continue;
    GR=gr; GC=gc; used++;
    bool hasSharedGate=false; for(int g=nb;g<nw;g++) if(need[g]&&reads[g]>=2) hasSharedGate=true; if(hasSharedGate) sharedGate++;
    // execute needed gates in index order
    vector<int> rem=reads; int remGates=0; for(int g=nb;g<nw;g++) if(need[g]) remGates++;
    for(int g=nb;g<=nw;g++){
      // state before gate g (or final when g==nw)
      if(g<nw && !need[g]) continue;
      u32 L[40]; int n=0; for(int i=0;i<g&&i<nw;i++) if(need[i]&&rem[i]>0) L[n++]=words[i];
      if(g==nw) break;
      int K=remGates+1-n; sort(L,L+n);
      if(K>=0&&K<=2){ bool ok = (K==0)? (cover(L,n)&&tightOK(L,n)) : (K==1? k1OK(L,n) : k2OK(L,n)); nstates[K]++; if(!ok){ bad++; if(bad<5){ printf("VIOLATION seed=%llu it=%d K=%d T=%u L:",(unsigned long long)seed,it,K,T); for(int i=0;i<n;i++) printf(" %u",L[i]); printf("\n"); } } }
      else if(K<0){ printf("negative K?\n"); }
      else nstates[3]++;
      if(!cover(L,n)){ bad++; printf("COVER VIOLATION\n"); }
      rem[opa[g]]--; rem[opb[g]]--; remGates--;
    }
  }
  printf("seed %llu: circuits used %llu (with a shared gate: %llu); states tested K0=%llu K1=%llu K2=%llu (K>=3: %llu); violations=%llu\n",(unsigned long long)seed,(unsigned long long)used,(unsigned long long)sharedGate,(unsigned long long)nstates[0],(unsigned long long)nstates[1],(unsigned long long)nstates[2],(unsigned long long)nstates[3],(unsigned long long)bad);
  return bad?1:0;
}
