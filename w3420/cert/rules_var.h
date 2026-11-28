// Pruning rules for live-set states (L-meta-3420 search).  A word w is 24 bits: E(w) = bits 0..11 (edge rows),
// I(w) = bits 12..23 (independent-set rows).  Target T: grid = GR x GC with GR = E(T), GC = complement of I(T).
// P(w) = (E(w) & GR) x (~I(w) & GC) is the rectangle of cells (e,m) that w "separates" (w(e)=1, w(m)=0).
#pragma once
#include <bits/stdc++.h>
typedef uint32_t u32; typedef uint64_t u64;
static uint16_t GR=0xFFF, GC=0xFFF;                 // grid of the target (T = 4095: all 12 x 12)
static int GGMODE=3; static int GTMODE=3; // bit0: inner tests, bit1: outer test
static u64 CNT_COVER=0, CNT_TIGHT=0, CNT_TARGET=0, CNT_CG=0;   // statistics (not thread safe; use -DSTATS only single-threaded)
#define MAXN 48
static inline void availInit(const u32*L,int n,uint16_t av[][12],uint16_t rowsT,uint16_t colsT){
  for(int i=0;i<n;i++){ uint16_t c=(~(L[i]>>12))&colsT; for(int e=0;e<12;e++) av[i][e]=(((L[i]>>e)&1)&&((rowsT>>e)&1))?c:0; } }
// cover: every cell of the grid lies in some P(w)
static inline bool cover(const u32*L,int n){
#ifdef STATS
  CNT_COVER++;
#endif
  for(int e=0;e<12;e++){ if(!((GR>>e)&1)) continue; u32 acc=GC; for(int i=0;i<n;i++) if((L[i]>>e)&1) acc&=(L[i]>>12); if(acc) return false; }
  return true; }
// rectangle propagation on the sub-grid rowsT x colsT: false = no family of pairwise disjoint rectangles
// R_i inside P(L[i]) (one per list entry, possibly empty) tiles the sub-grid.
static bool tiles(const u32*L,int n,uint16_t rowsT,uint16_t colsT){
  uint16_t av[MAXN][12]; availInit(L,n,av,rowsT,colsT);
  for(int iter=0;iter<40;iter++){
    bool changed=false; uint16_t twice[12];
    for(int e=0;e<12;e++){ uint16_t o=0,t=0; for(int i=0;i<n;i++){ t|=o&av[i][e]; o|=av[i][e]; } if(((rowsT>>e)&1) && o!=colsT) return false; twice[e]=t; }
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
static inline bool tightOK(const u32*L,int n){
#ifdef STATS
  CNT_TIGHT++;
#endif
  return tiles(L,n,GR,GC); }
static inline bool tightTarget(const u32*L,int n,uint16_t r,uint16_t c){
#ifdef STATS
  CNT_TARGET++;
#endif
  return tiles(L,n,r&GR,c&GC); }
// private cells (covered by exactly one list entry), their hulls, and the conflict graph (hulls that meet)
struct CG_{ int n; uint16_t rows[MAXN],cols[MAXN]; u64 adj[MAXN]; bool covered; };
static void conflictGraph(const u32*L,int n,CG_&g){
#ifdef STATS
  CNT_CG++;
#endif
  uint16_t av[MAXN][12]; g.n=n; g.covered=true; availInit(L,n,av,GR,GC);
  uint16_t twice[12];
  for(int e=0;e<12;e++){ uint16_t o=0,t=0; for(int i=0;i<n;i++){ t|=o&av[i][e]; o|=av[i][e]; } if(((GR>>e)&1) && o!=GC) g.covered=false; twice[e]=t; }
  for(int i=0;i<n;i++){ g.rows[i]=0; g.cols[i]=0; g.adj[i]=0; for(int e=0;e<12;e++){ uint16_t p=av[i][e]&~twice[e]; if(p){ g.rows[i]|=1<<e; g.cols[i]|=p; } } }
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if((g.rows[i]&g.rows[j])&&(g.cols[i]&g.cols[j])){ g.adj[i]|=1ull<<j; g.adj[j]|=1ull<<i; }
}
// 2-colour the components that have edges; false if some component is not bipartite
static bool twoColour(const CG_&g,int*col,int*comp,int&nc){
  int n=g.n; nc=0; for(int i=0;i<n;i++){ col[i]=-1; comp[i]=-1; }
  for(int st=0;st<n;st++) if(col[st]<0 && g.adj[st]){ col[st]=0; comp[st]=nc; int stack[MAXN],sp=0; stack[sp++]=st;
    while(sp){ int v=stack[--sp]; for(int u=0;u<n;u++) if((g.adj[v]>>u)&1){ if(col[u]<0){ col[u]=1-col[v]; comp[u]=nc; stack[sp++]=u; } else if(col[u]==col[v]) return false; } } nc++; }
  return true; }
static inline u32 ideal(const u32*L,int n){ u32 E=0,I=0xFFF; for(int i=0;i<n;i++){ E|=L[i]&0xFFF; I&=(L[i]>>12); } return E|(I<<12); }
// RULE G(r): all entries are read once, exactly one future gate is read r times (r = 2 or 3).
static bool gateTest(const u32*L,int n,int r){
  CG_ g; conflictGraph(L,n,g); if(!g.covered) return false;
  int col[MAXN],comp[MAXN],nc; if(!twoColour(g,col,comp,nc)) return false;
  for(int c=0;c<nc;c++){
    bool any=false;
    for(int side=0;side<2&&!any;side++){
      u32 UL[MAXN],OL[MAXN]; int nu=0,no=0; uint16_t hr=0,hc=0;
      for(int i=0;i<n;i++){ bool inX=(comp[i]==c&&col[i]==side), inY=(comp[i]==c&&col[i]!=side);
        if(!inY) UL[nu++]=L[i];
        if(!inX) OL[no++]=L[i];
        if(inX){ hr|=g.rows[i]; hc|=g.cols[i]; } }
      if(nu<2) continue;
      if((GTMODE&1) && !tightTarget(UL,nu,hr,hc)) continue;                       // inner
      if(GTMODE&2){ u32 w=ideal(UL,nu); for(int q=0;q<r;q++) OL[no++]=w;
      if(!cover(OL,no)) continue;
      if(!tightOK(OL,no)) continue; }                                // outer
      any=true;
    }
    if(!any) return false;
  }
  return true;
}
// RULE K1: at most one extra read in the future.
static bool k1OK(const u32*L,int n){
  CG_ g; conflictGraph(L,n,g); if(!g.covered) return false;
  int col[MAXN],comp[MAXN],nc; if(!twoColour(g,col,comp,nc)) return false;
  if(tightOK(L,n)) return true;                                                               // no extra read
  u32 M2[MAXN]; memcpy(M2,L,4*n);
  for(int u=0;u<n;u++){ if(u>0&&L[u]==L[u-1]) continue; M2[n]=L[u]; if(tightOK(M2,n+1)) return true; }   // an entry is read twice
  return gateTest(L,n,2);                                                                     // a future gate is read twice
}
// RULE GG: all entries read once, two future gates are read twice each.
static bool twoGates(const u32*L,int n){
  CG_ g; conflictGraph(L,n,g); if(!g.covered) return false;
  int vs[MAXN],nv=0; for(int i=0;i<n;i++) if(g.adj[i]) vs[nv++]=i;
  if(nv==0) return true;
  int col[MAXN]; int c[MAXN]; for(int i=0;i<nv;i++) c[i]=-1;
  int pos=0;
  while(pos>=0){
    c[pos]++; if(c[pos]>2){ c[pos]=-1; pos--; continue; }
    bool good=true; for(int q=0;q<pos;q++) if(((g.adj[vs[pos]]>>vs[q])&1) && c[q]==c[pos]){ good=false; break; }
    if(!good) continue;
    if(pos<nv-1){ pos++; continue; }
    for(int i=0;i<n;i++) col[i]=-1; for(int q=0;q<nv;q++) col[vs[q]]=c[q];
    u32 U1[MAXN],T2[3*MAXN],OL[MAXN],S[MAXN]; int n1=0,n2=0,no=0,ns=0; uint16_t h1r=0,h1c=0,h2r=0,h2c=0;
    for(int i=0;i<n;i++){
      if(col[i]==1||col[i]==-1) U1[n1++]=L[i];
      if(col[i]!=0) S[ns++]=L[i];
      if(col[i]==-1||col[i]==0) OL[no++]=L[i];
      if(col[i]==1){ h1r|=g.rows[i]; h1c|=g.cols[i]; }
      if(col[i]==2){ h2r|=g.rows[i]; h2c|=g.cols[i]; }
      if(col[i]==2||col[i]==-1) T2[n2++]=L[i];
      if(col[i]==1||col[i]==-1){ T2[n2++]=L[i]; T2[n2++]=L[i]; } }
    bool ok=true;
    if((GGMODE&1) && h1r && !tightTarget(U1,n1,h1r,h1c)) ok=false;
    if((GGMODE&4) && ok && h2r && n2<=MAXN && !tightTarget(T2,n2,h2r,h2c)) ok=false;
    if((GGMODE&2) && ok){ u32 w=ideal(S,ns); for(int q=0;q<4;q++) OL[no++]=w; if(!cover(OL,no)||!tightOK(OL,no)) ok=false; }
    if(ok) return true;
  }
  return false;
}
// RULE K2: at most two extra reads in the future.  (L must be sorted so that equal words are adjacent.)
static bool k2OK(const u32*L,int n){
  if(!cover(L,n)) return false;
  if(k1OK(L,n)) return true;
  u32 M2[MAXN];
  for(int u=0;u<n;u++){ if(u>0&&L[u]==L[u-1]) continue; int m=0; for(int i=0;i<n;i++){ M2[m++]=L[i]; if(i==u) M2[m++]=L[u]; } if(k1OK(M2,n+1)) return true; }
  if(gateTest(L,n,3)) return true;
  if(twoGates(L,n)) return true;
  return false;
}
