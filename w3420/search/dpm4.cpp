// Memoised multiplicity-first DP: state = multiset of leaf copies (each read exactly once), K = s+1-|M| extra
// reads reserved for future gates.  Tests: cover; K==0: rectangle test; K==1: bipartite test.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef uint32_t u32; typedef uint64_t u64;
static const u32 BASE[10]={5521457,8532035,3227782,430348,11083800,113184,902208,13501056,15731968,5689661};
static const u32 T=4095, ONES=16777215;
static int RP[4][24]={{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23},{5,11,8,3,4,0,9,10,2,6,7,1,12,13,22,17,23,15,18,19,20,21,14,16},{2,1,0,4,3,8,7,6,5,10,9,11,20,21,17,22,23,14,18,19,12,13,15,16},{8,11,5,4,3,2,10,9,0,7,6,1,20,21,15,14,16,22,18,19,12,13,17,23}};
static u32 PT[4][3][256];
static inline u32 perm(int g,u32 w){return PT[g][0][w&255]|PT[g][1][(w>>8)&255]|PT[g][2][(w>>16)&255];}
struct St{ uint8_t n; u32 w[16]; bool operator==(const St&o)const{ return n==o.n && memcmp(w,o.w,4*n)==0; } };
static inline bool lessSt(const St&a,const St&b){ if(a.n!=b.n) return a.n<b.n; for(int i=0;i<a.n;i++){ if(a.w[i]!=b.w[i]) return a.w[i]<b.w[i]; } return false; }
static inline bool dominated(u32 w,u32 d){ return ((w&4095)&~d)==0 && ((d&~w)&16773120)==0; }
static inline bool cover(const u32*L,int n){
  for(int e=0;e<12;e++){ u32 acc=0xFFF; for(int i=0;i<n;i++) if((L[i]>>e)&1) acc&=(L[i]>>12); if(acc) return false; }
  return true; }
static int USESYM=1, TEST=1, CG=1;
static bool tightOK(const u32*L,int n){
  uint16_t av[32][12];
  for(int i=0;i<n;i++){ u32 c=(~(L[i]>>12))&0xFFF; for(int e=0;e<12;e++) av[i][e]=((L[i]>>e)&1)?c:0; }
  for(int iter=0;iter<30;iter++){
    bool changed=false; uint16_t twice[12];
    for(int e=0;e<12;e++){ uint16_t o=0,t=0; for(int i=0;i<n;i++){ t|=o&av[i][e]; o|=av[i][e]; } if(o!=0xFFF) return false; twice[e]=t; }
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
static bool bipOK(const u32*L,int n){
  uint16_t av[32][12];
  for(int i=0;i<n;i++){ u32 c=(~(L[i]>>12))&0xFFF; for(int e=0;e<12;e++) av[i][e]=((L[i]>>e)&1)?c:0; }
  uint16_t twice[12];
  for(int e=0;e<12;e++){ uint16_t o=0,t=0; for(int i=0;i<n;i++){ t|=o&av[i][e]; o|=av[i][e]; } if(o!=0xFFF) return false; twice[e]=t; }
  uint16_t rows[32],cols[32];
  for(int i=0;i<n;i++){ rows[i]=0; cols[i]=0; for(int e=0;e<12;e++){ uint16_t p=av[i][e]&~twice[e]; if(p){ rows[i]|=1<<e; cols[i]|=p; } } }
  u32 adj[32]; for(int i=0;i<n;i++) adj[i]=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if((rows[i]&rows[j])&&(cols[i]&cols[j])){ adj[i]|=1u<<j; adj[j]|=1u<<i; }
  int col[32]; for(int i=0;i<n;i++) col[i]=-1;
  for(int st=0;st<n;st++) if(col[st]<0){ col[st]=0; int stack[32],sp=0; stack[sp++]=st; while(sp){ int v=stack[--sp]; for(int u=0;u<n;u++) if((adj[v]>>u)&1){ if(col[u]<0){ col[u]=1-col[v]; stack[sp++]=u; } else if(col[u]==col[v]) return false; } } }
  return true;
}

// ---- K==1 test v2: exists U (leaf set of the one shared gate G), |U|>=2, such that
//   small U (<=SMALLU leaves): some read-once formula word G over exactly U has tightOK((M-U)+{G,G});
//   large U: outer tightOK((M-U)+{ghat,ghat}) and inner: U alone can partition hull(Z), Z = cells no leaf of M-U covers.
static int EXU=1, SMALLU=4;
static bool tightTarget(const u32*L,int n,uint16_t rowsT,uint16_t colsT){ // partition of rowsT x colsT by one rectangle per leaf
  uint16_t av[32][12];
  for(int i=0;i<n;i++){ u32 c=(~(L[i]>>12))&0xFFF&colsT; for(int e=0;e<12;e++) av[i][e]=(((L[i]>>e)&1)&&((rowsT>>e)&1))?c:0; }
  for(int iter=0;iter<30;iter++){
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
// all words of read-once formulas using exactly the leaves U[0..k) ; returns true if some word g passes tightOK(O+{g,g})
static bool smallU(const u32*U,int k,const u32*O,int no){
  // enumerate by merging: state = current multiset of words; recursive
  u32 cur[8]; memcpy(cur,U,4*k);
  struct R{ static bool go(u32*cur,int k,const u32*O,int no){
    if(k==1){ u32 M2[32]; memcpy(M2,O,4*no); M2[no]=cur[0]; M2[no+1]=cur[0]; if(!cover(M2,no+2)) return false; return tightOK(M2,no+2); }
    for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)for(int op=0;op<2;op++){ u32 w=op?(cur[i]|cur[j]):(cur[i]&cur[j]); u32 nx[8]; int m=0; for(int q=0;q<k;q++) if(q!=i&&q!=j) nx[m++]=cur[q]; nx[m++]=w; if(go(nx,k-1,O,no)) return true; }
    return false; } };
  return R::go(cur,k,O,no);
}
static bool existsU(const u32*L,int n){
  for(u32 mask=3;mask<(1u<<n);mask++){
    int k=__builtin_popcount(mask); if(k<2) continue;
    bool skip=false; for(int i=1;i<n&&!skip;i++) if(L[i]==L[i-1] && ((mask>>i)&1) && !((mask>>(i-1))&1)) skip=true;
    if(skip) continue;
    u32 E=0,I=0xFFF; u32 O[32],U[32]; int no=0,nu=0;
    for(int i=0;i<n;i++){ if((mask>>i)&1){ E|=L[i]&0xFFF; I&=(L[i]>>12); U[nu++]=L[i]; } else O[no++]=L[i]; }
    if(k<=SMALLU){ if(smallU(U,nu,O,no)) return true; continue; }
    u32 g=E|(I<<12); u32 M2[32]; memcpy(M2,O,4*no); M2[no]=g; M2[no+1]=g;
    if(!cover(M2,no+2)) continue;
    if(!tightOK(M2,no+2)) continue;
    // inner demand
    uint16_t zr=0,zc=0; for(int e=0;e<12;e++){ uint16_t cov=0; for(int i=0;i<no;i++) if((O[i]>>e)&1) cov|=(~(O[i]>>12))&0xFFF; uint16_t z=(~cov)&0xFFF; if(z){ zr|=1<<e; zc|=z; } }
    if(zr && !tightTarget(U,nu,zr,zc)) continue;
    return true;
  }
  return false;
}
static bool nodeOK(const u32*M,int n,int K){ if(!cover(M,n)) return false; if(TEST&&K==0) return tightOK(M,n); if(CG&&K==1&&!bipOK(M,n)) return false; if(EXU&&K==1){ u32 S[32]; memcpy(S,M,4*n); sort(S,S+n); return existsU(S,n); } return true; }
static inline void canon(St&s){
  sort(s.w,s.w+s.n); if(!USESYM) return; St best=s;
  for(int g=1;g<4;g++){ St t; t.n=s.n; for(int i=0;i<s.n;i++) t.w[i]=perm(g,s.w[i]); sort(t.w,t.w+t.n); if(lessSt(t,best)) best=t; }
  s=best; }
int main(int argc,char**argv){
  int N=argc>1?atoi(argv[1]):14; USESYM=argc>2?atoi(argv[2]):1; TEST=argc>3?atoi(argv[3]):1; CG=argc>4?atoi(argv[4]):1; EXU=argc>5?atoi(argv[5]):1; SMALLU=argc>6?atoi(argv[6]):4;
  for(int g=0;g<4;g++)for(int b=0;b<3;b++)for(int v=0;v<256;v++){u32 x=0;for(int k=0;k<8;k++)if((v>>k)&1)x|=1u<<RP[g][8*b+k];PT[g][b][v]=x;}
  vector<St> cur; u64 rootsAll=0;
  for(int root:{9,10}){ int Ktot=N+1-root; vector<int> ex(root,0);
    function<void(int,int)> gen=[&](int pos,int left){
      if(pos==root){ St r; memset(&r,0,sizeof r); r.n=0; for(int i=0;i<root;i++) for(int q=0;q<=ex[i];q++) r.w[r.n++]=BASE[i]; rootsAll++; if(nodeOK(r.w,r.n,left)){ canon(r); cur.push_back(r);} return; }
      for(int e=0;e<=left;e++){ ex[pos]=e; gen(pos+1,left-e); } ex[pos]=0; };
    if(Ktot>=0) gen(0,Ktot); }
  sort(cur.begin(),cur.end(),lessSt); cur.erase(unique(cur.begin(),cur.end()),cur.end());
  printf("N=%d roots tested=%llu surviving (up to sym)=%zu\n",N,(unsigned long long)rootsAll,cur.size());
  u64 total=0, totalK[8]={0}; u64 found=0;
  for(int s=N;s>=1;s--){
    map<int,u64> hist; for(auto&x:cur){ hist[s+1-x.n]++; totalK[min(7,s+1-(int)x.n)]++; } total+=cur.size();
    printf("level s=%d states=%zu byK:",s,cur.size()); for(auto&p:hist) printf(" K%d:%llu",p.first,(unsigned long long)p.second); printf("\n"); fflush(stdout);
    if(cur.empty()) break;
    vector<vector<St>> outs(omp_get_max_threads());
    #pragma omp parallel
    { auto&out=outs[omp_get_thread_num()];
      #pragma omp for schedule(dynamic,64)
      for(size_t idx=0;idx<cur.size();idx++){ const St&M=cur[idx]; int n=M.n; int K=s+1-n;
        for(int i=0;i<n;i++){ if(i>0&&M.w[i-1]==M.w[i]) continue;
          for(int j=i+1;j<n;j++){ if(M.w[j]==M.w[i]) continue; if(M.w[j-1]==M.w[j] && j-1>i) continue;
            u32 a=M.w[i],b=M.w[j];
            for(int op=0;op<2;op++){ u32 w=op?(a|b):(a&b);
              bool bad=dominated(w,0)||dominated(w,ONES); for(int k=0;k<10&&!bad;k++) if(dominated(w,BASE[k])) bad=true; for(int k=0;k<n&&!bad;k++) if(dominated(w,M.w[k])) bad=true;
              if(bad) continue;
              for(int r=1;r<=1+K;r++){ int n2=n-2+r, K2=K-(r-1), s2=s-1;
                if(s2==0){ if(n2==1&&w==T){ 
                  #pragma omp atomic
                  found++; } continue; }
                if(n2<2) continue;
                St t; memset(&t,0,sizeof t); t.n=n2; int m=0; for(int k=0;k<n;k++){ if(k==i||k==j) continue; t.w[m++]=M.w[k]; } for(int q=0;q<r;q++) t.w[m++]=w;
                if(!nodeOK(t.w,n2,K2)) continue;
                canon(t); out.push_back(t);
              } } } } }
    }
    vector<St> nxt; for(auto&o:outs){ nxt.insert(nxt.end(),o.begin(),o.end()); }
    sort(nxt.begin(),nxt.end(),lessSt); nxt.erase(unique(nxt.begin(),nxt.end()),nxt.end());
    cur.swap(nxt);
  }
  printf("total states=%llu byK:",(unsigned long long)total); for(int k=0;k<8;k++) printf(" %llu",(unsigned long long)totalK[k]); printf(" found=%llu\n",(unsigned long long)found);
}
