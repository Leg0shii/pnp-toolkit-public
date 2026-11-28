// Branch-and-bound cost of the class-rule refutations needed by the memo table, for several static vertex orders
// and with "re-check only the classes that can have changed".
#include "rulesK.h"
using namespace std;
static const u32 BASE[10]={113184, 430348, 902208, 3227782, 5521457, 5689661, 8532035, 11083800, 13501056, 15731968};
static const u32 T=4095, ONES=16777215;
static inline bool dominated(u32 w,u32 d){ return ((w&4095)&~d)==0 && ((d&~w)&16773120)==0; }
typedef vector<u32> St;
static inline bool sideOK(u32 w,const St&L){ if(dominated(w,0)||dominated(w,ONES)) return false; for(int q=0;q<10;q++) if(dominated(w,BASE[q])) return false; for(u32 x:L) if(dominated(w,x)) return false; return true; }
static u64 NODES=0, SUBS=0;
// returns true if some labelling survives. recheck: 0 = all classes, 1 = only affected classes
static bool bb(const CG_&g,const int*S,int ns,int K,u64 freeMask,u64 allV,int recheck){
  int c[MAXN]; u64 M[8]; uint16_t hr[8],hc[8]; for(int i=0;i<8;i++){ M[i]=0; hr[i]=0; hc[i]=0; }
  function<bool(int,u64)> go=[&](int pos,u64 un)->bool{ NODES++; if(pos==ns) return true; int v=S[pos]; u64 un2=un&~(1ull<<v);
    for(int col=0;col<=K;col++){ bool good=true; for(int q=0;q<pos;q++) if(c[q]==col&&((g.adj[v]>>S[q])&1)){ good=false; break; } if(!good) continue;
      c[pos]=col; uint16_t shr=hr[col],shc=hc[col]; u64 sM=M[col]; if(col>0){ M[col]|=1ull<<v; hr[col]|=g.rows[v]; hc[col]|=g.cols[v]; }
      bool ok=true; u64 cum=freeMask|un2; int hi = recheck? (col==0? K : col) : K;
      for(int i=1;i<=K&&ok;i++){ cum|=M[i]; if(i<=hi && hr[i]){ SUBS++; if(!subCover(g,cum,hr[i],hc[i])) ok=false; } }
      if(ok&&go(pos+1,un2)) return true; M[col]=sM; hr[col]=shr; hc[col]=shc; }
    return false; };
  return go(0,allV); }

static bool bbD(const CG_&g,const int*S,int ns,int K,u64 freeMask,u64 allV){
  int c[MAXN]; u64 M[8]; uint16_t hr[8],hc[8]; int cnt[8]; for(int i=0;i<8;i++){ M[i]=0; hr[i]=0; hc[i]=0; cnt[i]=0; }
  function<bool(int,u64,int,u64)> go=[&](int pos,u64 un,int nd,u64 dmask)->bool{ NODES++;
    if(pos==ns){ for(int i=1;i<=K;i++) if(cnt[i]==1) return false; return true; }
    int v=S[pos]; u64 un2=un&~(1ull<<v);
    // option D (label -1)
    if(nd<K){ int mxUsed=0; for(int i=1;i<=K;i++) if(cnt[i]) mxUsed=i; if(nd+1+mxUsed<=K){ c[pos]=-1; if(go(pos+1,un2,nd+1,dmask|(1ull<<v))) return true; } }
    for(int col=0;col<=K-nd;col++){ bool good=true; for(int q=0;q<pos;q++) if(c[q]==col&&((g.adj[v]>>S[q])&1)){ good=false; break; } if(!good) continue;
      // a multi class that would stay a singleton is useless: it needs a second, non-adjacent, still unassigned vertex
      if(col>0 && cnt[col]==0){ bool partner=false; for(int q=pos+1;q<ns;q++) if(!((g.adj[v]>>S[q])&1)){ partner=true; break; } if(!partner) continue; }
      c[pos]=col; uint16_t shr=hr[col],shc=hc[col]; u64 sM=M[col]; if(col>0){ M[col]|=1ull<<v; hr[col]|=g.rows[v]; hc[col]|=g.cols[v]; cnt[col]++; }
      bool ok=true; u64 cum=freeMask|un2|dmask;
      for(int i=1;i<=K&&ok;i++){ cum|=M[i]; if(hr[i]){ SUBS++; if(!subCover(g,cum,hr[i],hc[i])) ok=false; } }
      if(ok&&go(pos+1,un2,nd,dmask)) return true; M[col]=sM; hr[col]=shr; hc[col]=shc; if(col>0) cnt[col]--; }
    return false; };
  return go(0,allV,0,0); }
static void order(const CG_&g,int*vs,int nv,int mode){
  auto deg=[&](int x){ return __builtin_popcountll(g.adj[x]); };
  if(mode==0){ sort(vs,vs+nv,[&](int x,int y){ return deg(x)!=deg(y)? deg(x)>deg(y) : x<y; }); return; }
  if(mode==1){ sort(vs,vs+nv,[&](int x,int y){ return deg(x)!=deg(y)? deg(x)<deg(y) : x<y; }); return; }
  if(mode==2){ sort(vs,vs+nv); return; }                       // list order
  if(mode==3||mode==4){ // greedy: next = most neighbours already placed, ties by degree (3) / by hull size (4)
    vector<int> out; u64 placed=0; vector<int> rest(vs,vs+nv);
    auto hull=[&](int x){ return __builtin_popcount(g.rows[x])*__builtin_popcount(g.cols[x]); };
    while(!rest.empty()){ int best=0; auto keyf=[&](int x){ int a=__builtin_popcountll(g.adj[x]&placed); return make_tuple(-a, mode==3? -deg(x) : -hull(x), x); };
      for(size_t q=1;q<rest.size();q++) if(keyf(rest[q])<keyf(rest[best])) best=q;
      out.push_back(rest[best]); placed|=1ull<<rest[best]; rest.erase(rest.begin()+best); }
    copy(out.begin(),out.end(),vs); return; }
  if(mode==5){ auto hull=[&](int x){ return __builtin_popcount(g.rows[x])*__builtin_popcount(g.cols[x]); }; sort(vs,vs+nv,[&](int x,int y){ return hull(x)!=hull(y)? hull(x)>hull(y) : x<y; }); return; }
}
int main(){ const int NM=6; u64 nodesD[NM][8]={{0}}, subsD[NM][8]={{0}}; u64 nodes[NM][8]={{0}}, subsA[NM][8]={{0}}, subsR[NM][8]={{0}}, calls[8]={0};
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
            CG_ g; conflictGraph(t.data(),n2,g); int vs[MAXN],nv=0; u64 freeMask=0,allV=0; for(int q=0;q<n2;q++){ if(g.adj[q]){ vs[nv++]=q; allV|=1ull<<q; } else freeMask|=1ull<<q; }
            for(int m=0;m<NM;m++){ int o[MAXN]; memcpy(o,vs,sizeof(int)*nv); order(g,o,nv,m);
              NODES=0; SUBS=0; if(bb(g,o,nv,K,freeMask,allV,0)){ printf("inconsistent\n"); return 3; } nodes[m][K]+=NODES; subsA[m][K]+=SUBS;
              NODES=0; SUBS=0; if(bb(g,o,nv,K,freeMask,allV,1)){ printf("inconsistent (recheck)\n"); return 3; } subsR[m][K]+=SUBS;
              NODES=0; SUBS=0; if(bbD(g,o,nv,K,freeMask,allV)){ printf("inconsistent (D)\n"); return 3; } nodesD[m][K]+=NODES; subsD[m][K]+=SUBS; } } } } }
    cur.swap(nxt); }
  const char*nm[NM]={"degree desc","degree asc","list order","greedy adjacency, ties degree","greedy adjacency, ties hull","hull size desc"};
  printf("refuted calls by K (1..4): %llu %llu %llu %llu\n",(unsigned long long)calls[1],(unsigned long long)calls[2],(unsigned long long)calls[3],(unsigned long long)calls[4]);
  for(int m=0;m<NM;m++){ u64 tn=0,ta=0,tr=0; printf("%-30s nodes by K:",nm[m]); for(int K=1;K<=4;K++){ printf(" %llu",(unsigned long long)nodes[m][K]); tn+=nodes[m][K]; ta+=subsA[m][K]; tr+=subsR[m][K]; } printf(" | total nodes %llu, sub-covers (all classes) %llu, (affected classes only) %llu\n",(unsigned long long)tn,(unsigned long long)ta,(unsigned long long)tr);
    u64 dn=0,ds=0; printf("%-30s D-form nodes by K:",""); for(int K=1;K<=4;K++){ printf(" %llu",(unsigned long long)nodesD[m][K]); dn+=nodesD[m][K]; ds+=subsD[m][K]; } printf(" | total nodes %llu, sub-covers %llu\n",(unsigned long long)dn,(unsigned long long)ds); }
}
