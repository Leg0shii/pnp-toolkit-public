// For the K = 0 refutations needed by the memo table: where is the first conflict edge?
#include "rulesK.h"
using namespace std;
static const u32 BASE[10]={113184, 430348, 902208, 3227782, 5521457, 5689661, 8532035, 11083800, 13501056, 15731968};
static const u32 ONES=16777215;
static inline bool dominated(u32 w,u32 d){ return ((w&4095)&~d)==0 && ((d&~w)&16773120)==0; }
typedef vector<u32> St;
static inline bool sideOK(u32 w,const St&L){ if(dominated(w,0)||dominated(w,ONES)) return false; for(int q=0;q<10;q++) if(dominated(w,BASE[q])) return false; for(u32 x:L) if(dominated(w,x)) return false; return true; }
int main(){ u64 calls=0, withW=0, hullsScanW=0, hullsScanList=0, nsum=0, privW0=0, pairsList=0;
  set<St> cur; { St a(BASE,BASE+10); sort(a.begin(),a.end()); cur.insert(a); St b; for(int i=0;i<10;i++) if(BASE[i]!=5689661) b.push_back(BASE[i]); sort(b.begin(),b.end()); cur.insert(b); }
  for(int s=14;s>=1;s--){ set<St> nxt;
    for(const St&L:cur){ int n=L.size();
      for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){ u32 a=L[i],b=L[j];
        for(int op=0;op<2;op++){ u32 w=op?(a|b):(a&b); if(!sideOK(w,L)) continue;
          for(int ka=0;ka<2;ka++)for(int kb=0;kb<2;kb++){ int n2=n-1+ka+kb; if(n2>s) continue;
            St t; t.push_back(w); for(int k=0;k<n;k++){ if(k==i&&!ka) continue; if(k==j&&!kb) continue; t.push_back(L[k]); }   // new word first, rest in old order
            if(n2==1) continue; if(!cover(t.data(),n2)) continue; if(s-1==0) continue;
            int K=s-n2; St ts=t; sort(ts.begin(),ts.end()); if(ruleK(ts.data(),n2,K)){ nxt.insert(ts); continue; }
            if(K!=0) continue; calls++; nsum+=n2;
            CG_ g; conflictGraph(t.data(),n2,g);
            if(g.adj[0]) withW++; if(!g.rows[0]) privW0++;
            // scan: positions in list order (w first); count hulls needed until the first conflicting pair (i<j): need hulls 0..j
            int firstJ=n2; for(int y=0;y<n2&&firstJ==n2;y++) for(int x=0;x<y;x++) if((g.adj[y]>>x)&1){ firstJ=y; break; }
            hullsScanW+=firstJ+1; pairsList+= (u64)firstJ*(firstJ+1)/2;
          } } } }
    cur.swap(nxt); }
  printf("K=0 refutations: %llu ; average live words %.2f ; the new word has a conflict edge in %.1f%% ; the new word has no private cell in %.1f%% ; scanning (new word first, then old order) needs %.2f hulls on average until the first conflict (%.1f pair tests)\n",
    (unsigned long long)calls,(double)nsum/calls,100.0*withW/calls,100.0*privW0/calls,(double)hullsScanW/calls,(double)pairsList/calls);
}
