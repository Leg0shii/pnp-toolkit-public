// Analysis of the rule evaluations needed by the memo table (no symmetry, side condition 'dom' = checker mode with
// dominance vs base12+live is selectable): for every child of a table state that is NOT kept, how hard is the refutation?
#include "rulesK.h"
using namespace std;
static const u32 BASE[10]={113184, 430348, 902208, 3227782, 5521457, 5689661, 8532035, 11083800, 13501056, 15731968};
static const u32 T=4095, ONES=16777215;
static inline bool dominated(u32 w,u32 d){ return ((w&4095)&~d)==0 && ((d&~w)&16773120)==0; }
typedef vector<u32> St;
static int SIDE=0;
static inline bool sideOK(u32 w,u32 a,u32 b,const St&L){
  if(SIDE==0){ if(dominated(w,0)||dominated(w,ONES)) return false; for(int q=0;q<10;q++) if(dominated(w,BASE[q])) return false; for(u32 x:L) if(dominated(w,x)) return false; return true; }
  return !(dominated(w,0)||dominated(w,ONES)||dominated(w,a)||dominated(w,b)); }
// B&B restricted to an ordered vertex subset S (the rest counts as unassigned = in every cover set); returns true if some
// labelling of S survives (so S does not refute); counts nodes
static u64 NODES=0;
static bool survives(const CG_&g,const int*S,int ns,int K,u64 freeMask,u64 allV){
  int c[MAXN]; u64 M[8]; uint16_t hr[8],hc[8]; for(int i=0;i<8;i++){ M[i]=0; hr[i]=0; hc[i]=0; }
  u64 inS=0; for(int q=0;q<ns;q++) inS|=1ull<<S[q];
  function<bool(int,u64)> go=[&](int pos,u64 un)->bool{ NODES++; if(pos==ns) return true; int v=S[pos]; u64 un2=un&~(1ull<<v);
    for(int col=0;col<=K;col++){ bool good=true; for(int q=0;q<pos;q++) if(c[q]==col&&((g.adj[v]>>S[q])&1)){ good=false; break; } if(!good) continue;
      c[pos]=col; uint16_t shr=hr[col],shc=hc[col]; u64 sM=M[col]; if(col>0){ M[col]|=1ull<<v; hr[col]|=g.rows[v]; hc[col]|=g.cols[v]; }
      bool ok=true; u64 cum=freeMask|un2; for(int i=1;i<=K&&ok;i++){ cum|=M[i]; if(hr[i]&&!subCover(g,cum,hr[i],hc[i])) ok=false; }
      if(ok&&go(pos+1,un2)) return true; M[col]=sM; hr[col]=shr; hc[col]=shc; }
    return false; };
  return go(0,allV); }
int main(int argc,char**argv){ int S0=14; SIDE=argc>1?atoi(argv[1]):0; int MAXK=argc>2?atoi(argv[2]):6;
  set<St> cur; { St a(BASE,BASE+10); sort(a.begin(),a.end()); cur.insert(a); St b; for(int i=0;i<10;i++) if(BASE[i]!=5689661) b.push_back(BASE[i]); sort(b.begin(),b.end()); cur.insert(b); }
  u64 total=0, kidsAll=0, kept=0, refK[8]={0}, nodesK[8]={0}, notCol[8]={0}, minS[8][10]={{0}}, nodesMinS[8]={0}, statesNeedK1=0, vcnt[8][20]={{0}}, edgesHist[8]={0};
  u64 nodesDefault=0;
  for(int s=S0;s>=1;s--){ total+=cur.size(); set<St> nxt;
    for(const St&L:cur){ int n=L.size(); bool needK1=false;
      for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){ u32 a=L[i],b=L[j];
        for(int op=0;op<2;op++){ u32 w=op?(a|b):(a&b); if(!sideOK(w,a,b,L)) continue;
          for(int ka=0;ka<2;ka++)for(int kb=0;kb<2;kb++){ int n2=n-1+ka+kb; if(n2>s) continue;
            St t; for(int k=0;k<n;k++){ if(k==i&&!ka) continue; if(k==j&&!kb) continue; t.push_back(L[k]); } t.push_back(w);
            if(n2==1){ if(w==T) printf("FOUND\n"); continue; }
            sort(t.begin(),t.end()); if(!cover(t.data(),n2)) continue; if(s-1==0) continue;
            int K=s-n2; kidsAll++;
            if(K>MAXK || ruleK(t.data(),n2,K)){ kept++; nxt.insert(t); continue; }
            // refuted child: analyse
            refK[K]++; if(K>=1) needK1=true;
            CG_ g; conflictGraph(t.data(),n2,g); int vs[MAXN],nv=0; u64 freeMask=0,allV=0; for(int q=0;q<n2;q++){ if(g.adj[q]){ vs[nv++]=q; allV|=1ull<<q; } else freeMask|=1ull<<q; }
            vcnt[K][nv]++;
            if(K==0) continue;
            // default order (degree descending)
            int ord[MAXN]; memcpy(ord,vs,sizeof(int)*nv); std::sort(ord,ord+nv,[&](int x,int y){ int dx=__builtin_popcountll(g.adj[x]),dy=__builtin_popcountll(g.adj[y]); return dx!=dy? dx>dy : x<y; });
            NODES=0; if(survives(g,ord,nv,K,freeMask,allV)){ printf("inconsistent\n"); return 3; } nodesK[K]+=NODES; nodesDefault+=NODES;
            // pure colourability: drop cover conditions (set hulls to 0) -> use a copy with rows=0
            { CG_ h=g; for(int q=0;q<n2;q++){ h.rows[q]=0; h.cols[q]=0; } NODES=0; if(!survives(h,ord,nv,K,freeMask,allV)) notCol[K]++; }
            // smallest refuting subset (by size, then best node count over a few orders)
            bool done=false;
            for(int sz=1;sz<=nv&&!done;sz++){ u64 best=~0ull; 
              vector<int> idx(sz); iota(idx.begin(),idx.end(),0);
              while(true){ int S[MAXN]; for(int q=0;q<sz;q++) S[q]=vs[idx[q]];
                std::sort(S,S+sz); 
                do{ NODES=0; if(!survives(g,S,sz,K,freeMask,allV)){ best=min(best,NODES); } }while(sz<=5 && next_permutation(S,S+sz));
                int p=sz-1; while(p>=0&&idx[p]==nv-sz+p) p--; if(p<0) break; idx[p]++; for(int q=p+1;q<sz;q++) idx[q]=idx[q-1]+1; }
              if(best!=~0ull){ minS[K][sz>9?9:sz]++; nodesMinS[K]+=best; done=true; } }
          } } }
      if(needK1) statesNeedK1++;
    }
    cur.swap(nxt); }
  printf("side=%d maxK=%d: table states=%llu children (after side/size/cover)=%llu kept(in table)=%llu\n",SIDE,MAXK,(unsigned long long)total,(unsigned long long)kidsAll,(unsigned long long)kept);
  printf("table states with at least one refuted child needing K>=1: %llu\n",(unsigned long long)statesNeedK1);
  for(int K=0;K<=6;K++) if(refK[K]){ printf(" K=%d: refuted children=%llu",K,(unsigned long long)refK[K]);
    if(K>=1){ printf("  branch nodes (degree order)=%llu  not even (K+1)-colourable=%llu  smallest refuting subset size histogram:",(unsigned long long)nodesK[K],(unsigned long long)notCol[K]); for(int z=1;z<10;z++) if(minS[K][z]) printf(" |S|=%d:%llu",z,(unsigned long long)minS[K][z]); printf("  branch nodes with best subset+order=%llu",(unsigned long long)nodesMinS[K]); }
    printf("  #conflict vertices histogram:"); for(int z=0;z<20;z++) if(vcnt[K][z]) printf(" %d:%llu",z,(unsigned long long)vcnt[K][z]); printf("\n"); }
  printf("total branch nodes, degree order: %llu\n",(unsigned long long)nodesDefault);
}
