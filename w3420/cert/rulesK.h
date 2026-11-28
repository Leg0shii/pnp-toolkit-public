// Uniform class rule for any number K of future extra reads (see NOTES-search.md, "Class rule").
#pragma once
#include <bits/stdc++.h>
typedef uint32_t u32; typedef uint64_t u64;
static uint16_t GR=0xFFF, GC=0xFFF;
#define MAXN 48
static u64 CNT_CG=0, CNT_SUBCOVER=0, CNT_ASSIGN=0;
static inline bool cover(const u32*L,int n){
  for(int e=0;e<12;e++){ if(!((GR>>e)&1)) continue; u32 acc=GC; for(int i=0;i<n;i++) if((L[i]>>e)&1) acc&=(L[i]>>12); if(acc) return false; }
  return true; }
struct CG_{ int n; uint16_t E[MAXN],NI[MAXN]; uint16_t rows[MAXN],cols[MAXN]; u64 adj[MAXN]; bool covered; };
static void conflictGraph(const u32*L,int n,CG_&g){
  CNT_CG++;
  g.n=n; g.covered=true; uint16_t once[12],twice[12];
  for(int i=0;i<n;i++){ g.E[i]=L[i]&GR; g.NI[i]=(~(L[i]>>12))&GC; }
  for(int e=0;e<12;e++){ uint16_t o=0,t=0; for(int i=0;i<n;i++) if((g.E[i]>>e)&1){ t|=o&g.NI[i]; o|=g.NI[i]; } if(((GR>>e)&1) && o!=GC) g.covered=false; once[e]=o; twice[e]=t; }
  for(int i=0;i<n;i++){ g.rows[i]=0; g.cols[i]=0; g.adj[i]=0; for(int e=0;e<12;e++) if((g.E[i]>>e)&1){ uint16_t p=g.NI[i]&~twice[e]; if(p){ g.rows[i]|=1<<e; g.cols[i]|=p; } } }
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if((g.rows[i]&g.rows[j])&&(g.cols[i]&g.cols[j])){ g.adj[i]|=1ull<<j; g.adj[j]|=1ull<<i; }
}
// do the entries with index in `mask` cover the rectangle hr x hc ?
static inline bool subCover(const CG_&g,u64 mask,uint16_t hr,uint16_t hc){
  CNT_SUBCOVER++;
  for(int e=0;e<12;e++) if((hr>>e)&1){ uint16_t o=0; for(int i=0;i<g.n;i++) if(((mask>>i)&1)&&((g.E[i]>>e)&1)) o|=g.NI[i]; if((o&hc)!=hc) return false; }
  return true; }
// CLASS RULE (K): is there a map c from the conflict vertices to {0..K}, proper for the conflict graph, such that
// for every i >= 1 the entries {x : 1 <= c(x) <= i} together with the non-conflict entries cover the hull of the
// private cells of class i ?   (branch and bound; a partial map is abandoned when even the optimistic cover set
// "classes 1..i + unassigned + non-conflict" misses a cell of the hull collected so far for class i)
static u64 CNT_NODES=0; static long FUEL=-1; static u64 CNT_FUELOUT=0;
static bool ruleK(const u32*L,int n,int K){
  CG_ g; conflictGraph(L,n,g); if(!g.covered) return false;
#ifdef EXACTV
  int vs[MAXN],nv=0; u64 freeMask=0; bool anyEdge=false; for(int i=0;i<n;i++){ if(g.adj[i]) anyEdge=true; if(g.rows[i]) vs[nv++]=i; else freeMask|=1ull<<i; }
  if(!anyEdge) return true;
#else
  int vs[MAXN],nv=0; u64 freeMask=0; for(int i=0;i<n;i++){ if(g.adj[i]) vs[nv++]=i; else freeMask|=1ull<<i; }
  if(nv==0) return true;
#endif
#ifdef MUT6
  K=K-1; if(K<0) return false;                    // (mutation) one class too few
#endif
#ifdef MUT7
  { uint16_t r=0; for(int i=0;i<n;i++) r|=g.rows[i]; (void)r; }
#endif
  if(K==0) return false;
  std::sort(vs,vs+nv,[&](int a,int b){ int da=__builtin_popcountll(g.adj[a]),db=__builtin_popcountll(g.adj[b]); return da!=db? da>db : a<b; });
  struct R{ const CG_&g; int*vs; int nv; int K; u64 freeMask; int c[MAXN]; u64 M[8]; uint16_t hr[8],hc[8]; long fuel; bool out;
    bool go(int pos,int mx,u64 unassigned){
      CNT_NODES++; if(fuel>=0){ if(fuel==0){ out=true; return true; } fuel--; }
      if(pos==nv) return true;
      int v=vs[pos]; u64 un2=unassigned&~(1ull<<v);
#if defined(MUT5) || defined(UNORDERED)
      for(int col=0; col<=K && col<=mx+1; col++){            // labels in order of first use (only valid when classes are interchangeable)
#else
      for(int col=0; col<=K; col++){                         // the classes are ordered, so every label must be tried
#endif
        bool good=true; for(int q=0;q<pos;q++) if(c[q]==col && ((g.adj[v]>>vs[q])&1)){ good=false; break; }
        if(!good) continue;
        c[pos]=col; uint16_t shr=hr[col],shc=hc[col]; u64 sM=M[col];
        if(col>0){ M[col]|=1ull<<v; hr[col]|=g.rows[v]; hc[col]|=g.cols[v];
#ifdef MUT8
          hc[col]|=GC;                             // (mutation) demand the full column range
#endif
        }
        int mx2=std::max(mx,col); bool ok=true; u64 cum=freeMask|un2;
#ifdef MUT1
        cum=un2;                                   // (mutation) forget the non-conflict entries
#endif
#ifdef UNORDERED
        for(int i=1;i<=K;i++) cum|=M[i];           // variant: every class may use all classified words (no order)
#endif
        for(int i=1;i<=K&&ok;i++){ cum|=M[i];
#ifdef MUT2
          cum=freeMask|un2|M[i];                   // (mutation) only the class itself, not the lower classes
#endif
          if(hr[i] && !subCover(g,cum,hr[i],hc[i])) ok=false; }
        if(ok && go(pos+1,mx2,un2)) return true;
        M[col]=sM; hr[col]=shr; hc[col]=shc;
      }
      return false; } } r{g,vs,nv,K,freeMask};
  for(int i=0;i<8;i++){ r.M[i]=0; r.hr[i]=0; r.hc[i]=0; }
  u64 un=0; for(int q=0;q<nv;q++) un|=1ull<<vs[q];
  r.fuel=FUEL; r.out=false; bool res=r.go(0,0,un); if(r.out) CNT_FUELOUT++; return res;
}
