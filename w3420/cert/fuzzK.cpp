// Fuzz test of the class rule: random AND/OR DAGs with shared gates / shared inputs.  Every state along an
// execution of the DAG is feasible with exactly kappa = (#remaining gates) + 1 - |live| future extra reads,
// so ruleK(live, kappa) must hold (and ruleK(live, k) for k > kappa).
#include "rulesK.h"
using namespace std;
static const u32 BASE[10]={5521457,8532035,3227782,430348,11083800,113184,902208,13501056,15731968,5689661};
int main(int argc,char**argv){
  u64 seed=argc>1?atoll(argv[1]):1; int iters=argc>2?atoi(argv[2]):100000; int mode=argc>3?atoi(argv[3]):0;
  mt19937_64 rng(seed); u64 nst[8]={0}, bad=0, used=0, sharedGate=0, nested=0;
  for(int it=0;it<iters;it++){
    int nb=3+rng()%8; u32 words[64]; int nw=0; int gs=2+rng()%4; u32 gm=((1u<<gs)-1); u32 wm=gm|(gm<<12);
    if(mode==2){ nb=2+rng()%6; for(int i=0;i<nb;i++) words[nw++]=rng()&wm; } else
    if(mode==1){ int dens=1+rng()%3; for(int i=0;i<nb;i++){ u32 w=rng()&0xFFFFFF; for(int d=1;d<dens;d++) w&=rng(); if(rng()&1) w|=rng()&rng()&0xFFFFFF; words[nw++]=w&0xFFFFFF; } }
    else { int perm[10]; iota(perm,perm+10,0); shuffle(perm,perm+10,rng); for(int i=0;i<nb;i++) words[nw++]=BASE[perm[i]]; }
    int ng=(mode==2)? 2+rng()%8 : 3+rng()%12; int opa[64],opb[64]; int style=rng()%4;
    for(int g=0;g<ng;g++){ int a,b,tries=0;
      do{ if(style==0){ a=rng()%nw; b=rng()%nw; }
          else if(style==1){ a=nw-1-(rng()%min(nw,3)); b=rng()%nw; }
          else if(style==2){ a=(nw>nb&&rng()%2)? nb+rng()%(nw-nb) : rng()%nw; b=(nw>nb&&rng()%2)? nb+rng()%(nw-nb) : rng()%nw; }
          else { a=rng()%nw; b=nw-1-(rng()%min(nw,5)); }
          tries++; }while(a==b&&tries<50);
      if(a==b) break; u32 w=(rng()&1)?(words[a]|words[b]):(words[a]&words[b]); opa[nw]=a; opb[nw]=b; words[nw++]=w; }
    if(nw<=nb) continue;
    int out=nw-1; vector<int> need(nw,0), reads(nw,0); need[out]=1;
    for(int g=nw-1;g>=nb;g--) if(need[g]){ need[opa[g]]=1; need[opb[g]]=1; reads[opa[g]]++; reads[opb[g]]++; }
    u32 T=words[out]; uint16_t gr=T&0xFFF, gc=(~(T>>12))&0xFFF; if(mode==2){ gr&=gm; gc&=gm; } if(!gr||!gc) continue;
    GR=gr; GC=gc; used++;
    int nsg=0; for(int g=nb;g<nw;g++) if(need[g]&&reads[g]>=2) nsg++; if(nsg) sharedGate++; if(nsg>=2) nested++;
    vector<int> rem=reads; int remGates=0; for(int g=nb;g<nw;g++) if(need[g]) remGates++;
    for(int g=nb;g<nw;g++){
      if(!need[g]) continue;
      u32 L[64]; int n=0; for(int i=0;i<g;i++) if(need[i]&&rem[i]>0) L[n++]=words[i];
      int K=remGates+1-n; if(K<0){ printf("negative K?\n"); return 2; }
      if(n<=40 && K<=6){ sort(L,L+n);
        if(!cover(L,n)){ bad++; printf("COVER VIOLATION\n"); }
        bool ok=ruleK(L,n,K); nst[K>7?7:K]++;
        if(!ok){ bad++; if(bad<4){ printf("VIOLATION seed=%llu it=%d K=%d T=%u L:",(unsigned long long)seed,it,K,T); for(int i=0;i<n;i++) printf(" %u",L[i]); printf("\n"); } } }
      rem[opa[g]]--; rem[opb[g]]--; remGates--;
    }
  }
  printf("seed %llu mode %d: circuits %llu (shared gate: %llu, >=2 shared gates: %llu); states by K:",(unsigned long long)seed,mode,(unsigned long long)used,(unsigned long long)sharedGate,(unsigned long long)nested); for(int k=0;k<8;k++) printf(" %llu",(unsigned long long)nst[k]); printf("; violations=%llu\n",(unsigned long long)bad);
  return bad?1:0;
}
