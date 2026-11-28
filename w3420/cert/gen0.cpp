// Certificate generator: live-set DP with rules cover / dominance by 0, ones, own operands / K0 (rectangle test) /
// K1 / K2 (rules.h), memoised up to the 4 row symmetries.  Writes the table of states.
#include "rules0.h"
using namespace std;
static const u32 BASE[10]={5521457,8532035,3227782,430348,11083800,113184,902208,13501056,15731968,5689661};
static const u32 T=4095, ONES=16777215;
static int RP[4][24]={{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23},{5,11,8,3,4,0,9,10,2,6,7,1,12,13,22,17,23,15,18,19,20,21,14,16},{2,1,0,4,3,8,7,6,5,10,9,11,20,21,17,22,23,14,18,19,12,13,15,16},{8,11,5,4,3,2,10,9,0,7,6,1,20,21,15,14,16,22,18,19,12,13,17,23}};
static inline u32 perm(int g,u32 w){ u32 x=0; for(int r=0;r<24;r++) if((w>>r)&1) x|=1u<<RP[g][r]; return x; }
typedef vector<u32> St;
static inline bool dominated(u32 w,u32 d){ return ((w&4095)&~d)==0 && ((d&~w)&16773120)==0; }
static int USESYM=1, MAXK=2;
static St canon(St s){ sort(s.begin(),s.end()); if(!USESYM) return s; St best=s; for(int g=1;g<4;g++){ St t(s.size()); for(size_t i=0;i<s.size();i++) t[i]=perm(g,s[i]); sort(t.begin(),t.end()); if(t<best) best=t; } return best; }
int main(int argc,char**argv){
  int S0=argc>1?atoi(argv[1]):14; USESYM=argc>2?atoi(argv[2]):1; MAXK=argc>3?atoi(argv[3]):2; const char*outf=argc>4?argv[4]:nullptr; int rootmode=argc>5?atoi(argv[5]):0; SUBMODE=argc>6?atoi(argv[6]):0;
  set<St> cur; if(rootmode==0||rootmode==9) cur.insert(canon(St(BASE,BASE+9))); if(rootmode==0||rootmode==10) cur.insert(canon(St(BASE,BASE+10)));
  FILE*f=outf?fopen(outf,"w"):nullptr; u64 total=0, found=0;
  u64 nPairOps=0,nDom=0,nKids=0,nSize=0,nCover=0,nK0=0,nK1=0,nK2=0,nLookup=0, byK[8]={0};
  for(int s=S0;s>=1;s--){
    printf("level s=%d states=%zu\n",s,cur.size()); total+=cur.size();
    set<St> nxt;
    for(const St&L:cur){ int n=L.size(); int K=s+1-n; byK[K>7?7:K]++;
      if(f){ fprintf(f,"%d %d",s,n); for(u32 w:L) fprintf(f," %u",w); fprintf(f,"\n"); }
      for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){ u32 a=L[i],b=L[j];
        for(int op=0;op<2;op++){ u32 w=op?(a|b):(a&b); nPairOps++;
          if(dominated(w,0)||dominated(w,ONES)||dominated(w,a)||dominated(w,b)){ nDom++; continue; }
          for(int kf=0;kf<4;kf++){ int ka=kf&1,kb=kf>>1; int n2=n-1+ka+kb; nKids++;
            if(n2>s){ nSize++; continue; }
            St t; for(int k=0;k<n;k++){ if(k==i&&!ka) continue; if(k==j&&!kb) continue; t.push_back(L[k]); } t.push_back(w);
            if(n2==1){ if(w==T){ found++; printf("FOUND\n"); } continue; }
            sort(t.begin(),t.end());
            if(!cover(t.data(),n2)){ nCover++; continue; }
            if(s-1==0) continue;
            int K2=s-n2;
            if(K2==0){ if(!tightOK(t.data(),n2)){ nK0++; continue; } }
            else if(K2==1&&MAXK>=1){ if(!k1OK(t.data(),n2)){ nK1++; continue; } }
            else if(K2==2&&MAXK>=2){ if(!k2OK(t.data(),n2)){ nK2++; continue; } }
            nLookup++; nxt.insert(canon(t));
          } } }
    }
    cur.swap(nxt);
  }
  if(f) fclose(f);
  printf("total states=%llu found=%llu byK:",(unsigned long long)total,(unsigned long long)found); for(int k=0;k<8;k++) printf(" %llu",(unsigned long long)byK[k]); printf("\n");
  printf("work: pair-ops=%llu dominated=%llu children=%llu size-pruned=%llu cover-pruned=%llu K0-pruned=%llu K1-pruned=%llu K2-pruned=%llu table-lookups=%llu\n",(unsigned long long)nPairOps,(unsigned long long)nDom,(unsigned long long)nKids,(unsigned long long)nSize,(unsigned long long)nCover,(unsigned long long)nK0,(unsigned long long)nK1,(unsigned long long)nK2,(unsigned long long)nLookup);
  printf("tiles outcomes: fail-cover=%llu fail-hull-iter0=%llu fail-later=%llu pass=%llu total-iterations=%llu\n",(unsigned long long)TS_cov,(unsigned long long)TS_hull0,(unsigned long long)TS_later,(unsigned long long)TS_pass,(unsigned long long)TS_iters);
  printf("primitive calls: cover=%llu tiles(full grid)=%llu tiles(sub-grid)=%llu conflict-graphs=%llu\n",(unsigned long long)CNT_COVER,(unsigned long long)CNT_TIGHT,(unsigned long long)CNT_TARGET,(unsigned long long)CNT_CG);
}
