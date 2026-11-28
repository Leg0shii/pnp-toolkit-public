// Dynamic vertex choice (fewest labels still allowed) versus static orders, m = false table refutations.
#include "rulesK.h"
using namespace std;
static const u32 BASE[10]={113184, 430348, 902208, 3227782, 5521457, 5689661, 8532035, 11083800, 13501056, 15731968};
static const u32 ONES=16777215;
typedef vector<u32> St;
static inline bool sideOK(u32 w,const St&L){ if(w==0||w==ONES) return false; for(int q=0;q<10;q++) if(w==BASE[q]) return false; for(u32 x:L) if(w==x) return false; return true; }
static u64 NODES=0, SUBS=0;
// dynamic: mode 0 = fewest allowed labels (ties: most placed neighbours, then degree); mode 1 = additionally forward check (a vertex with no allowed label kills the node)
static bool bbDyn(const CG_&g,const int*V,int nv,int K,u64 freeMask,int mode){
  int lab[MAXN]; for(int i=0;i<g.n;i++) lab[i]=-2; u64 M[8]; uint16_t hr[8],hc[8]; for(int i=0;i<8;i++){ M[i]=0; hr[i]=0; hc[i]=0; }
  function<bool(u64)> go=[&](u64 un)->bool{ NODES++; if(!un) return true;
    int best=-1,bestAllowed=99,bestPl=-1,bestDeg=-1;
    for(int q=0;q<nv;q++){ int v=V[q]; if(!((un>>v)&1)) continue; int allowed=0; for(int col=0;col<=K;col++){ bool ok=true; if(col==0){ for(int u=0;u<g.n;u++) if(((g.adj[v]>>u)&1)&&lab[u]==0){ ok=false; break; } } else if(g.adj[v]&M[col]) ok=false; if(ok) allowed++; }
      if(mode==1&&allowed==0) return false;
      int pl=__builtin_popcountll(g.adj[v]&~un), dg=__builtin_popcountll(g.adj[v]);
      if(allowed<bestAllowed||(allowed==bestAllowed&&(pl>bestPl||(pl==bestPl&&dg>bestDeg)))){ best=v; bestAllowed=allowed; bestPl=pl; bestDeg=dg; } }
    int v=best; u64 un2=un&~(1ull<<v);
    for(int col=0;col<=K;col++){ bool good=true; if(col==0){ for(int u=0;u<g.n;u++) if(((g.adj[v]>>u)&1)&&lab[u]==0){ good=false; break; } } else if(g.adj[v]&M[col]) good=false; if(!good) continue;
      lab[v]=col; uint16_t shr=hr[col],shc=hc[col]; u64 sM=M[col]; if(col>0){ M[col]|=1ull<<v; hr[col]|=g.rows[v]; hc[col]|=g.cols[v]; }
      bool ok=true; u64 cum=freeMask|un2; int hi=(col==0? K : col);
      for(int i=1;i<=K&&ok;i++){ cum|=M[i]; if(i<=hi&&hr[i]){ SUBS++; if(!subCover(g,cum,hr[i],hc[i])) ok=false; } }
      if(ok&&go(un2)) return true; lab[v]=-2; M[col]=sM; hr[col]=shr; hc[col]=shc; }
    return false; };
  u64 un=0; for(int q=0;q<nv;q++) un|=1ull<<V[q]; return go(un); }
int main(){ u64 nodes[2][8]={{0}}, subs[2][8]={{0}}, calls[8]={0};
  set<St> cur; { St a(BASE,BASE+10); sort(a.begin(),a.end()); cur.insert(a); St b; for(int i=0;i<10;i++) if(BASE[i]!=5689661) b.push_back(BASE[i]); sort(b.begin(),b.end()); cur.insert(b); }
  for(int s=14;s>=1;s--){ set<St> nxt;
    for(const St&L:cur){ int n=L.size();
      for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){ u32 a=L[i],b=L[j];
        for(int op=0;op<2;op++){ u32 w=op?(a|b):(a&b); if(!sideOK(w,L)) continue;
          for(int ka=0;ka<2;ka++)for(int kb=0;kb<2;kb++){ int n2=n-1+ka+kb; if(n2>s) continue;
            St t; for(int k=0;k<n;k++){ if(k==i&&!ka) continue; if(k==j&&!kb) continue; t.push_back(L[k]); } t.push_back(w);
            if(n2==1) continue; sort(t.begin(),t.end()); if(!cover(t.data(),n2)) continue; if(s-1==0) continue;
            int K=s-n2; if(ruleK(t.data(),n2,K)){ nxt.insert(t); continue; }
            if(K==0) continue; calls[K]++;
            CG_ g; conflictGraph(t.data(),n2,g); int vs[MAXN],nv=0; u64 freeMask=0; for(int q=0;q<n2;q++){ if(g.adj[q]) vs[nv++]=q; else freeMask|=1ull<<q; }
            for(int m=0;m<2;m++){ NODES=0; SUBS=0; if(bbDyn(g,vs,nv,K,freeMask,m)){ printf("inconsistent\n"); return 3; } nodes[m][K]+=NODES; subs[m][K]+=SUBS; } } } } }
    cur.swap(nxt); }
  const char*nm[2]={"dynamic: fewest allowed labels","dynamic + forward check"};
  for(int m=0;m<2;m++){ u64 tn=0,ts=0; printf("%-32s nodes by K:",nm[m]); for(int K=1;K<=4;K++){ printf(" %llu",(unsigned long long)nodes[m][K]); tn+=nodes[m][K]; ts+=subs[m][K]; } printf(" | total nodes %llu, sub-covers %llu\n",(unsigned long long)tn,(unsigned long long)ts); }
}
