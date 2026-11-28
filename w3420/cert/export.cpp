// Export of the DFS (no memo, no symmetry) and of rule test vectors.
// usage: export <side 0=dom 1=neq 2=none> <dfs-file> <vector-file> <vector-sampling>
#include "rulesK.h"
using namespace std;
static const u32 BASE[10]={5521457,8532035,3227782,430348,11083800,113184,902208,13501056,15731968,5689661};
static const u32 T=4095, ONES=16777215;
static inline bool dominated(u32 w,u32 d){ return ((w&4095)&~d)==0 && ((d&~w)&16773120)==0; }
static int SIDE=0, SAMPLE=10; static FILE*fd=nullptr,*fv=nullptr; static u64 nodes=0, calls=0, found=0, id=0;
// witness labelling (same search as ruleK, but returns the labels)
static bool ruleWitness(const u32*L,int n,int K,int*lab){
  CG_ g; conflictGraph(L,n,g); for(int i=0;i<n;i++) lab[i]=-1; if(!g.covered) return false;
  int vs[MAXN],nv=0; u64 freeMask=0; for(int i=0;i<n;i++){ if(g.adj[i]) vs[nv++]=i; else freeMask|=1ull<<i; }
  if(nv==0) return true; if(K==0) return false;
  std::sort(vs,vs+nv,[&](int a,int b){ int da=__builtin_popcountll(g.adj[a]),db=__builtin_popcountll(g.adj[b]); return da!=db? da>db : a<b; });
  int c[MAXN]; u64 M[8]; uint16_t hr[8],hc[8]; for(int i=0;i<8;i++){ M[i]=0; hr[i]=0; hc[i]=0; }
  function<bool(int,u64)> go=[&](int pos,u64 un)->bool{ if(pos==nv) return true; int v=vs[pos]; u64 un2=un&~(1ull<<v);
    for(int col=0;col<=K;col++){ bool good=true; for(int q=0;q<pos;q++) if(c[q]==col&&((g.adj[v]>>vs[q])&1)){ good=false; break; } if(!good) continue;
      c[pos]=col; uint16_t shr=hr[col],shc=hc[col]; u64 sM=M[col]; if(col>0){ M[col]|=1ull<<v; hr[col]|=g.rows[v]; hc[col]|=g.cols[v]; }
      bool ok=true; u64 cum=freeMask|un2; for(int i=1;i<=K&&ok;i++){ cum|=M[i]; if(hr[i]&&!subCover(g,cum,hr[i],hc[i])) ok=false; }
      if(ok&&go(pos+1,un2)) return true; M[col]=sM; hr[col]=shr; hc[col]=shc; }
    return false; };
  u64 un=0; for(int q=0;q<nv;q++) un|=1ull<<vs[q];
  if(!go(0,un)) return false; for(int q=0;q<nv;q++) lab[vs[q]]=c[q]; return true; }
static int rec(const u32*L,int n,int s,int depth){
  u64 my=id++; nodes++; int kids=0; long pos=0; if(fd){ fprintf(fd,"%d %d %d",depth,s,n); for(int i=0;i<n;i++) fprintf(fd," %u",L[i]); pos=ftell(fd); fprintf(fd," kids=      \n"); }
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){ u32 a=L[i],b=L[j];
    for(int op=0;op<2;op++){ u32 w=op?(a|b):(a&b);
      if(SIDE==0){ if(dominated(w,0)||dominated(w,ONES)||dominated(w,a)||dominated(w,b)) continue; } else if(SIDE==1){ if(w==a||w==b) continue; }
      for(int ka=0;ka<2;ka++)for(int kb=0;kb<2;kb++){ int n2=n-1+ka+kb; if(n2>s) continue;
        u32 t[16]; int m=0; for(int k=0;k<n;k++){ if(k==i&&!ka) continue; if(k==j&&!kb) continue; t[m++]=L[k]; } t[m++]=w;
        if(n2==1){ if(w==T) found++; continue; }
        sort(t,t+n2);
        if(!cover(t,n2)) continue;
        if(s-1==0) continue;
        int K2=s-n2; int lab[MAXN]; bool ok=ruleWitness(t,n2,K2,lab); calls++;
        if(ok!=ruleK(t,n2,K2)){ printf("MISMATCH between ruleK and ruleWitness\n"); exit(5); }
        if(fv && (calls%SAMPLE)==0){ fprintf(fv,"%d %d",K2,n2); for(int q=0;q<n2;q++) fprintf(fv," %u",t[q]); fprintf(fv," -> %d",(int)ok); if(ok){ fprintf(fv," labels"); for(int q=0;q<n2;q++) fprintf(fv," %d",lab[q]); } fprintf(fv,"\n"); }
        if(!ok) continue;
        kids++; rec(t,n2,s-1,depth+1);
      } } }
  if(fd){ long end=ftell(fd); fseek(fd,pos,SEEK_SET); fprintf(fd," kids=%-6d",kids); fseek(fd,end,SEEK_SET); }
  return kids; }
int main(int argc,char**argv){ SIDE=atoi(argv[1]); fd=fopen(argv[2],"w"); fv=fopen(argv[3],"w"); SAMPLE=atoi(argv[4]);
  u32 r9[9],r10[10]; memcpy(r9,BASE,36); memcpy(r10,BASE,40); sort(r9,r9+9); sort(r10,r10+10);
  rec(r9,9,14,0); u64 n9=nodes; rec(r10,10,14,0);
  fclose(fd); fclose(fv); printf("side=%d: DFS nodes root9=%llu root10=%llu total=%llu rule calls=%llu found=%llu\n",SIDE,(unsigned long long)n9,(unsigned long long)(nodes-n9),(unsigned long long)nodes,(unsigned long long)calls,(unsigned long long)found); }
