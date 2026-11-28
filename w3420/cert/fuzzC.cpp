// reads circuits (gencirc.py) for target 4095 and checks the class rule on every state along the execution
#include "rulesK.h"
using namespace std;
static const u32 BASE[10]={5521457,8532035,3227782,430348,11083800,113184,902208,13501056,15731968,5689661};
int main(int argc,char**argv){ int KMAX=argc>1?atoi(argv[1]):6; u64 nst[16]={0},bad=0,used=0,shared=0,skippedDup=0; int ng;
  while(scanf("%d",&ng)==1){ u32 words[64]; int opa[64],opb[64]; int nw=10; for(int i=0;i<10;i++) words[i]=BASE[i];
    for(int g=0;g<ng;g++){ int op,a,b; if(scanf("%d %d %d",&op,&a,&b)!=3) return 3; opa[nw]=a; opb[nw]=b; words[nw]=op?(words[a]|words[b]):(words[a]&words[b]); nw++; }
    int out=nw-1; if(words[out]!=4095){ printf("circuit does not compute 4095\n"); return 4; }
    vector<int> need(nw,0), reads(nw,0); need[out]=1; for(int g=nw-1;g>=10;g--) if(need[g]){ need[opa[g]]=1; need[opb[g]]=1; reads[opa[g]]++; reads[opb[g]]++; }
    used++; bool sh=false; for(int g=10;g<nw;g++) if(need[g]&&reads[g]>=2) sh=true; if(sh) shared++;
    vector<int> rem=reads; int remGates=0; for(int g=10;g<nw;g++) if(need[g]) remGates++;
    for(int g=10;g<nw;g++){ if(!need[g]) continue;
      u32 L[64]; int n=0; for(int i=0;i<g;i++) if(need[i]&&rem[i]>0) L[n++]=words[i];
      int K=remGates+1-n;
      if(n<=40&&K<=KMAX){ sort(L,L+n); if(!cover(L,n)){ bad++; printf("COVER VIOLATION\n"); }
        nst[K]++; if(!ruleK(L,n,K)){ bad++; if(bad<4){ printf("VIOLATION K=%d n=%d L:",K,n); for(int i=0;i<n;i++) printf(" %u",L[i]); printf("\n"); } } }
      rem[opa[g]]--; rem[opb[g]]--; remGates--; } }
  printf("circuits %llu (with shared gate %llu); states by K:",(unsigned long long)used,(unsigned long long)shared); for(int k=0;k<=KMAX;k++) printf(" %llu",(unsigned long long)nst[k]); printf("; violations=%llu\n",(unsigned long long)bad); return bad?1:0; }
