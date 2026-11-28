// DP over live sets for the #6816 search statement (L-meta-3420).
// State: sorted set of live words, s steps remaining. Transition: pick a<b live, op, keep flags.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef uint32_t u32; typedef uint64_t u64;
static const u32 BASE[10]={5521457,8532035,3227782,430348,11083800,113184,902208,13501056,15731968,5689661};
static u32 T=4095; static const u32 ONES=16777215;
static int RP[4][24]={{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23},{5,11,8,3,4,0,9,10,2,6,7,1,12,13,22,17,23,15,18,19,20,21,14,16},{2,1,0,4,3,8,7,6,5,10,9,11,20,21,17,22,23,14,18,19,12,13,15,16},{8,11,5,4,3,2,10,9,0,7,6,1,20,21,15,14,16,22,18,19,12,13,17,23}};
static u32 PT[4][3][256];
static inline u32 perm(int g,u32 w){return PT[g][0][w&255]|PT[g][1][(w>>8)&255]|PT[g][2][(w>>16)&255];}
struct St{ uint8_t n; u32 w[15];
  bool operator<(const St&o)const{ if(n!=o.n) return n<o.n; return memcmp(w,o.w,4*n)<0? true: false; }
  bool operator==(const St&o)const{ return n==o.n && memcmp(w,o.w,4*n)==0; } };
static inline bool lessSt(const St&a,const St&b){ if(a.n!=b.n) return a.n<b.n; for(int i=0;i<a.n;i++){ if(a.w[i]!=b.w[i]) return a.w[i]<b.w[i]; } return false; }
static inline bool dominated(u32 w,u32 d){ return ((w&4095)&~d)==0 && ((d&~w)&16773120)==0; }
static inline bool cover(const u32*L,int n){
  for(int e=0;e<12;e++){ if(!((T>>e)&1)) continue; u32 acc=0xFFF&~(T>>12); for(int i=0;i<n;i++) if((L[i]>>e)&1) acc&=(L[i]>>12); if(acc) return false; }
  return true; }
static int USESYM=1;
static inline void canon(St&s){
  sort(s.w,s.w+s.n);
  if(!USESYM) return;
  St best=s;
  for(int g=1;g<4;g++){ St t; t.n=s.n; for(int i=0;i<s.n;i++) t.w[i]=perm(g,s.w[i]); sort(t.w,t.w+t.n); if(lessSt(t,best)) best=t; }
  s=best; }
static u64 hashSt(const St&s){ u64 h=1469598103934665603ULL^s.n; for(int i=0;i<s.n;i++){ h^=s.w[i]; h*=1099511628211ULL; h^=h>>29; } return h; }
int main(int argc,char**argv){
  int S0=argc>1?atoi(argv[1]):14; int rootmode=argc>2?atoi(argv[2]):10; USESYM=argc>3?atoi(argv[3]):1; u64 cap=argc>4?atoll(argv[4]):200000000ULL; if(argc>5) T=atoi(argv[5]);
  for(int g=0;g<4;g++)for(int b=0;b<3;b++)for(int v=0;v<256;v++){u32 x=0;for(int k=0;k<8;k++)if((v>>k)&1)x|=1u<<RP[g][8*b+k];PT[g][b][v]=x;}
  vector<St> cur; if(rootmode>0){ St r; memset(&r,0,sizeof r); r.n=rootmode; for(int i=0;i<rootmode;i++) r.w[i]=BASE[i]; canon(r); cur.push_back(r); }
  if(rootmode==0){ cur.clear(); for(int n:{9,10}){ St r; memset(&r,0,sizeof r); r.n=n; for(int i=0;i<n;i++) r.w[i]=BASE[i]; canon(r); cur.push_back(r);} }
  if(rootmode<0){ cur.clear(); for(int mask=1;mask<1024;mask++){ St r; memset(&r,0,sizeof r); int n=0; for(int i=0;i<10;i++) if((mask>>i)&1) r.w[n++]=BASE[i]; r.n=n; if(n<2||n>S0+1) continue; if(!cover(r.w,n)) continue; canon(r); cur.push_back(r);} sort(cur.begin(),cur.end(),lessSt); }
  if(rootmode==-2){ cur.clear(); St r; memset(&r,0,sizeof r); r.n=0; for(int i=6;i<argc;i++) r.w[r.n++]=atoi(argv[i]); canon(r); cur.push_back(r); }
  int P=64; int NT=omp_get_max_threads();
  for(int s=S0;s>=1;s--){
    // histogram by size
    map<int,u64> hist; for(auto&x:cur) hist[x.n]++;
    printf("level s=%d states=%zu  sizes:",s,cur.size()); for(auto&p:hist) printf(" %d:%llu",p.first,(unsigned long long)p.second); printf("\n"); fflush(stdout);
    if(cur.empty()) break;
    vector<vector<St>> buckets(P); vector<omp_lock_t> locks(P); for(auto&l:locks) omp_init_lock(&l);
    atomic<u64> gen(0), found(0), trans(0); 
    #pragma omp parallel
    {
      vector<vector<St>> loc(P);
      #pragma omp for schedule(dynamic,256)
      for(size_t idx=0; idx<cur.size(); idx++){
        const St&L=cur[idx]; int n=L.n;
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
          u32 a=L.w[i], b=L.w[j];
          for(int op=0;op<2;op++){
            u32 w= op? (a|b):(a&b);
            bool bad=dominated(w,0)||dominated(w,ONES);
            for(int k=0;k<10&&!bad;k++) if(dominated(w,BASE[k])) bad=true;
            for(int k=0;k<n&&!bad;k++) if(dominated(w,L.w[k])) bad=true;
            if(bad) continue;
            trans++;
            for(int kf=0;kf<4;kf++){
              int ka=kf&1, kb=kf>>1; int n2=n-2+1+ka+kb;
              if(n2>s) continue; // need |L'| <= (s-1)+1
              St t; t.n=n2; int m=0; for(int k=0;k<n;k++){ if(k==i&&!ka) continue; if(k==j&&!kb) continue; t.w[m++]=L.w[k]; } t.w[m++]=w;
              if(n2==1){ if(w==T){ found++; printf("FOUND at s=%d\n",s); fflush(stdout);} continue; }
              if(!cover(t.w,n2)) continue;
              if(s-1==0) continue;
              canon(t); for(int k=n2;k<15;k++) t.w[k]=0;
              int bk=hashSt(t)%P; loc[bk].push_back(t); gen++;
              if(loc[bk].size()>=4096){ omp_set_lock(&locks[bk]); buckets[bk].insert(buckets[bk].end(),loc[bk].begin(),loc[bk].end()); omp_unset_lock(&locks[bk]); loc[bk].clear(); }
            }
          }
        }
      }
      for(int bk=0;bk<P;bk++){ omp_set_lock(&locks[bk]); buckets[bk].insert(buckets[bk].end(),loc[bk].begin(),loc[bk].end()); omp_unset_lock(&locks[bk]); }
    }
    u64 tot=0;
    #pragma omp parallel for schedule(dynamic,1) reduction(+:tot)
    for(int bk=0;bk<P;bk++){ auto&v=buckets[bk]; sort(v.begin(),v.end(),lessSt); v.erase(unique(v.begin(),v.end()),v.end()); tot+=v.size(); }
    printf("  s=%d: transitions(a,b,op ok)=%llu generated=%llu unique next=%llu found=%llu\n",s,(unsigned long long)trans.load(),(unsigned long long)gen.load(),(unsigned long long)tot,(unsigned long long)found.load()); fflush(stdout);
    if(tot>cap){ printf("cap exceeded\n"); return 2; }
    vector<St> nxt; nxt.reserve(tot); for(int bk=0;bk<P;bk++){ nxt.insert(nxt.end(),buckets[bk].begin(),buckets[bk].end()); vector<St>().swap(buckets[bk]); }
    cur.swap(nxt);
  }
  printf("done\n");
  return 0;
}
