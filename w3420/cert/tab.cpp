// Layered memo tables in the checker's convention (lookup first: the rule is only needed for children that are
// not in the next layer).  usage: tab <side> <sym 0|1> <rule> <maxK> [outfile]
//   side: 1 = m=true  (step word not dominated by any word of base12 or of the live list)
//         2 = m=false (step word not equal to any word of base12 or of the live list)      <- original statement
//         0 = dominance against 0, ones and the two operands only
//   rule: 0 = class rule for K <= maxK (kept when K > maxK)
//         1 = cheap witnesses only: K = 0: two private hulls meet; K >= 1: a (K+2)-clique in the conflict graph
#include "rulesK.h"
using namespace std;
static const u32 BASE[10]={113184, 430348, 902208, 3227782, 5521457, 5689661, 8532035, 11083800, 13501056, 15731968};
static const u32 T=4095, ONES=16777215;
static int RP[4][24]={{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23},{5,11,8,3,4,0,9,10,2,6,7,1,12,13,22,17,23,15,18,19,20,21,14,16},{2,1,0,4,3,8,7,6,5,10,9,11,20,21,17,22,23,14,18,19,12,13,15,16},{8,11,5,4,3,2,10,9,0,7,6,1,20,21,15,14,16,22,18,19,12,13,17,23}};
static inline u32 perm(int g,u32 w){ u32 x=0; for(int r=0;r<24;r++) if((w>>r)&1) x|=1u<<RP[g][r]; return x; }
static inline bool dominated(u32 w,u32 d){ return ((w&4095)&~d)==0 && ((d&~w)&16773120)==0; }
typedef vector<u32> St;
static int SIDE=2, SYM=0, RULE=0, MAXK=6;
static St canon(St s){ sort(s.begin(),s.end()); if(!SYM) return s; St best=s; for(int g=1;g<4;g++){ St t(s.size()); for(size_t i=0;i<s.size();i++) t[i]=perm(g,s[i]); sort(t.begin(),t.end()); if(t<best) best=t; } return best; }
static inline bool sideOK(u32 w,u32 a,u32 b,const St&L){
  if(SIDE==1){ if(dominated(w,0)||dominated(w,ONES)) return false; for(int q=0;q<10;q++) if(dominated(w,BASE[q])) return false; for(u32 x:L) if(dominated(w,x)) return false; return true; }
  if(SIDE==2){ if(w==0||w==ONES) return false; for(int q=0;q<10;q++) if(w==BASE[q]) return false; for(u32 x:L) if(w==x) return false; return true; }
  return !(dominated(w,0)||dominated(w,ONES)||dominated(w,a)||dominated(w,b)); }
static int maxClique(const CG_&g){ int n=g.n; int best=0; function<void(u64,int)> go=[&](u64 cand,int sz){ if(sz>best) best=sz; while(cand){ int v=__builtin_ctzll(cand); cand&=cand-1; if(sz+1+__builtin_popcountll(cand&g.adj[v])>best) go(cand&g.adj[v],sz+1); } }; u64 all=0; for(int i=0;i<n;i++) if(g.adj[i]) all|=1ull<<i; go(all,0); return best; }
static bool witness(const u32*L,int n,int K){ CG_ g; conflictGraph(L,n,g); if(!g.covered) return true; int mc=maxClique(g); return mc>=K+2; }   // true = refuted by a cheap witness
int main(int argc,char**argv){ SIDE=atoi(argv[1]); SYM=atoi(argv[2]); RULE=atoi(argv[3]); MAXK=atoi(argv[4]); const char*outf=argc>5?argv[5]:nullptr; size_t cap=argc>6?atoll(argv[6]):3000000;
  set<St> cur; { St a(BASE,BASE+10); cur.insert(canon(a)); St b; for(int i=0;i<10;i++) if(BASE[i]!=5689661) b.push_back(BASE[i]); cur.insert(canon(b)); }
  FILE*f=outf?fopen(outf,"w"):nullptr; u64 total=0, kids=0, inNext=0, refFull[8]={0}, refWit[8]={0}; vector<size_t> layer;
  for(int s=14;s>=1;s--){ total+=cur.size(); layer.push_back(cur.size()); set<St> nxt;
    if(cur.size()>cap){ printf("cap exceeded at s=%d (%zu states)\n",s,cur.size()); break; }
    for(const St&L:cur){ int n=L.size(); if(f){ fprintf(f,"%d %d",s,n); for(u32 w:L) fprintf(f," %u",w); fprintf(f,"\n"); }
      for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){ u32 a=L[i],b=L[j];
        for(int op=0;op<2;op++){ u32 w=op?(a|b):(a&b); if(!sideOK(w,a,b,L)) continue;
          for(int ka=0;ka<2;ka++)for(int kb=0;kb<2;kb++){ int n2=n-1+ka+kb; if(n2>s) continue;
            St t; for(int k=0;k<n;k++){ if(k==i&&!ka) continue; if(k==j&&!kb) continue; t.push_back(L[k]); } t.push_back(w);
            if(n2==1){ if(w==T) printf("FOUND\n"); continue; }
            sort(t.begin(),t.end()); if(!cover(t.data(),n2)) continue; if(s-1==0) continue;
            int K=s-n2; kids++;
            bool full = (K<=6) ? !ruleK(t.data(),n2,K) : false;          // refuted by the full class rule
            bool wit  = witness(t.data(),n2,K);                           // refuted by a cheap witness
            if(wit && !full){ printf("witness without full refutation?!\n"); return 3; }
            bool refuted = (RULE==0) ? (K<=MAXK && full) : wit;
            if(full) refFull[K>7?7:K]++; if(wit) refWit[K>7?7:K]++;
            if(!refuted){ inNext++; nxt.insert(canon(t)); }
          } } } }
    cur.swap(nxt); }
  if(f) fclose(f);
  const char*sn[]={"dom(0,ones,operands)","m=true dom(base12+live)","m=false eq(base12+live)"};
  printf("side=%s sym=%d rule=%s maxK=%d: table states=%llu ; per layer s=14..:",sn[SIDE],SYM,RULE?"cheap witnesses":"class rule",MAXK,(unsigned long long)total); for(size_t x:layer) printf(" %zu",x); printf("\n");
  printf("  children after side/size/cover=%llu ; kept (looked up in next layer)=%llu\n",(unsigned long long)kids,(unsigned long long)inNext);
  printf("  children refuted by the FULL rule, by K:"); for(int k=0;k<8;k++) if(refFull[k]) printf(" K%d:%llu",k,(unsigned long long)refFull[k]);
  printf("\n  of these, refuted by a cheap witness (K=0: edge, K>=1: (K+2)-clique), by K:"); for(int k=0;k<8;k++) if(refFull[k]) printf(" K%d:%llu",k,(unsigned long long)refWit[k]); printf("\n");
}
