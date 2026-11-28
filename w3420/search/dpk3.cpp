// DP over live sets for the #6816 search statement (L-meta-3420).
// State: sorted set of live words, s steps remaining. Transition: pick a<b live, op, keep flags.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
typedef uint32_t u32; typedef uint64_t u64;
static const u32 BASE[10]={5521457,8532035,3227782,430348,11083800,113184,902208,13501056,15731968,5689661};
static const u32 T=4095, ONES=16777215;
static int RP[4][24]={{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23},{5,11,8,3,4,0,9,10,2,6,7,1,12,13,22,17,23,15,18,19,20,21,14,16},{2,1,0,4,3,8,7,6,5,10,9,11,20,21,17,22,23,14,18,19,12,13,15,16},{8,11,5,4,3,2,10,9,0,7,6,1,20,21,15,14,16,22,18,19,12,13,17,23}};
static u32 PT[4][3][256];
static inline u32 perm(int g,u32 w){return PT[g][0][w&255]|PT[g][1][(w>>8)&255]|PT[g][2][(w>>16)&255];}
struct St{ uint8_t n; u32 w[15];
  bool operator<(const St&o)const{ if(n!=o.n) return n<o.n; return memcmp(w,o.w,4*n)<0? true: false; }
  bool operator==(const St&o)const{ return n==o.n && memcmp(w,o.w,4*n)==0; } };
static inline bool lessSt(const St&a,const St&b){ if(a.n!=b.n) return a.n<b.n; for(int i=0;i<a.n;i++){ if(a.w[i]!=b.w[i]) return a.w[i]<b.w[i]; } return false; }
static inline bool dominated(u32 w,u32 d){ return ((w&4095)&~d)==0 && ((d&~w)&16773120)==0; }
static inline bool cover(const u32*L,int n){
  for(int e=0;e<12;e++){ u32 acc=0xFFF; for(int i=0;i<n;i++) if((L[i]>>e)&1) acc&=(L[i]>>12); if(acc) return false; }
  return true; }
static int USESYM=1; static int TEST=1, CG=1, DOMMODE=0;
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


// ---------- K==1 test "k1OK": (C) tight(L)  or  (A) some leaf doubled  or  (B'') one future gate shared.
static int K1MODE=1;
static bool tightTarget(const u32*L,int n,uint16_t rowsT,uint16_t colsT){ // tiling of rowsT x colsT, at most one rectangle per leaf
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
static bool k1OK(const u32*L,int n){
  // zeroth-order privates and hulls
  uint16_t av[32][12];
  for(int i=0;i<n;i++){ u32 c=(~(L[i]>>12))&0xFFF; for(int e=0;e<12;e++) av[i][e]=((L[i]>>e)&1)?c:0; }
  uint16_t twice[12];
  for(int e=0;e<12;e++){ uint16_t o=0,t=0; for(int i=0;i<n;i++){ t|=o&av[i][e]; o|=av[i][e]; } if(o!=0xFFF) return false; twice[e]=t; }
  uint16_t rows[32],cols[32];
  for(int i=0;i<n;i++){ rows[i]=0; cols[i]=0; for(int e=0;e<12;e++){ uint16_t p=av[i][e]&~twice[e]; if(p){ rows[i]|=1<<e; cols[i]|=p; } } }
  u32 adj[32]; int ne=0; for(int i=0;i<n;i++) adj[i]=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if((rows[i]&rows[j])&&(cols[i]&cols[j])){ adj[i]|=1u<<j; adj[j]|=1u<<i; ne++; }
  int col[32],comp[32]; int nc=0; for(int i=0;i<n;i++){ col[i]=-1; comp[i]=-1; }
  for(int st=0;st<n;st++) if(col[st]<0 && adj[st]){ col[st]=0; comp[st]=nc; int stack[32],sp=0; stack[sp++]=st; while(sp){ int v=stack[--sp]; for(int u=0;u<n;u++) if((adj[v]>>u)&1){ if(col[u]<0){ col[u]=1-col[v]; comp[u]=nc; stack[sp++]=u; } else if(col[u]==col[v]) return false; } } nc++; }
  if(K1MODE==0) return true;
  if(tightOK(L,n)) return true;                                   // (C)
  for(int u=0;u<n;u++){ u32 M2[32]; memcpy(M2,L,4*n); M2[n]=L[u]; if(tightOK(M2,n+1)) return true; }   // (A)
  if(nc==0) return true;                                          // no information about a shared gate
  for(int c=0;c<nc;c++){
    bool anyOrient=false;
    for(int side=0;side<2&&!anyOrient;side++){
      // X = vertices of component c with colour `side` (inside U); Y = the other side (outside U)
      u32 UL[32],OL[32]; int nu=0,no=0; uint16_t hr=0,hc=0; u32 E=0,I=0xFFF;
      for(int i=0;i<n;i++){ bool inX=(comp[i]==c&&col[i]==side), inY=(comp[i]==c&&col[i]!=side);
        if(!inY){ UL[nu++]=L[i]; E|=L[i]&0xFFF; I&=(L[i]>>12); }
        if(!inX){ OL[no++]=L[i]; }
        if(inX){ hr|=rows[i]; hc|=cols[i]; } }
      if(nu<2) continue;
      if(!tightTarget(UL,nu,hr,hc)) continue;                    // inner: U tiles the hull of X's private cells
      u32 g=E|(I<<12); OL[no]=g; OL[no+1]=g;
      if(!cover(OL,no+2)) continue;
      if(!tightOK(OL,no+2)) continue;                            // outer with the ideal word of the largest possible U
      anyOrient=true;
    }
    if(!anyOrient) return false;
  }
  return true;
}

// ---------- K==2 test
static int K2MODE=1;
struct CG_{ int n; uint16_t rows[32],cols[32]; u32 adj[32]; bool covered; };
static void conflictGraph(const u32*L,int n,CG_&g){
  uint16_t av[32][12]; g.n=n; g.covered=true;
  for(int i=0;i<n;i++){ u32 c=(~(L[i]>>12))&0xFFF; for(int e=0;e<12;e++) av[i][e]=((L[i]>>e)&1)?c:0; }
  uint16_t twice[12];
  for(int e=0;e<12;e++){ uint16_t o=0,t=0; for(int i=0;i<n;i++){ t|=o&av[i][e]; o|=av[i][e]; } if(o!=0xFFF) g.covered=false; twice[e]=t; }
  for(int i=0;i<n;i++){ g.rows[i]=0; g.cols[i]=0; g.adj[i]=0; for(int e=0;e<12;e++){ uint16_t p=av[i][e]&~twice[e]; if(p){ g.rows[i]|=1<<e; g.cols[i]|=p; } } }
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) if((g.rows[i]&g.rows[j])&&(g.cols[i]&g.cols[j])){ g.adj[i]|=1u<<j; g.adj[j]|=1u<<i; }
}
// one shared gate read r times, all current leaves read once: bipartite + per-component orientation test
static bool gateTest(const u32*L,int n,int r){
  CG_ g; conflictGraph(L,n,g); if(!g.covered) return false;
  int col[32],comp[32]; int nc=0; for(int i=0;i<n;i++){ col[i]=-1; comp[i]=-1; }
  for(int st=0;st<n;st++) if(col[st]<0 && g.adj[st]){ col[st]=0; comp[st]=nc; int stack[32],sp=0; stack[sp++]=st; while(sp){ int v=stack[--sp]; for(int u=0;u<n;u++) if((g.adj[v]>>u)&1){ if(col[u]<0){ col[u]=1-col[v]; comp[u]=nc; stack[sp++]=u; } else if(col[u]==col[v]) return false; } } nc++; }
  for(int c=0;c<nc;c++){
    bool any=false;
    for(int side=0;side<2&&!any;side++){
      u32 UL[40],OL[40]; int nu=0,no=0; uint16_t hr=0,hc=0; u32 E=0,I=0xFFF;
      for(int i=0;i<n;i++){ bool inX=(comp[i]==c&&col[i]==side), inY=(comp[i]==c&&col[i]!=side);
        if(!inY){ UL[nu++]=L[i]; E|=L[i]&0xFFF; I&=(L[i]>>12); }
        if(!inX){ OL[no++]=L[i]; }
        if(inX){ hr|=g.rows[i]; hc|=g.cols[i]; } }
      if(nu<2) continue;
      if(!tightTarget(UL,nu,hr,hc)) continue;
      u32 w=E|(I<<12); for(int q=0;q<r;q++) OL[no++]=w;
      if(!cover(OL,no)) continue;
      if(!tightOK(OL,no)) continue;
      any=true;
    }
    if(!any) return false;
  }
  return true;
}
// two shared gates (each read twice), all current leaves read once
static bool twoGates(const u32*L,int n){
  CG_ g; conflictGraph(L,n,g); if(!g.covered) return false;
  int vs[32],nv=0; for(int i=0;i<n;i++) if(g.adj[i]) vs[nv++]=i;
  if(nv==0) return true;
  int col[32]; for(int i=0;i<n;i++) col[i]=-1;   // -1 = free
  // enumerate proper colourings of vs into {0,1,2}; class 1 = the lowest shared gate
  int pos=0; int c[32]; for(int i=0;i<nv;i++) c[i]=-1;
  while(pos>=0){
    c[pos]++; if(c[pos]>2){ c[pos]=-1; pos--; continue; }
    bool good=true; for(int q=0;q<pos;q++) if(((g.adj[vs[pos]]>>vs[q])&1) && c[q]==c[pos]){ good=false; break; }
    if(!good) continue;
    if(pos<nv-1){ pos++; continue; }
    // complete colouring
    for(int i=0;i<n;i++) col[i]=-1; for(int q=0;q<nv;q++) col[vs[q]]=c[q];
    u32 U1[40],T2[80],OL[60]; int n1=0,n2=0,no=0; uint16_t h1r=0,h1c=0,h2r=0,h2c=0; u32 E=0,I=0xFFF;
    for(int i=0;i<n;i++){
      if(col[i]!=0&&col[i]!=2){ U1[n1++]=L[i]; }                 // U1 inside X1 + free
      if(col[i]!=0){ E|=L[i]&0xFFF; I&=(L[i]>>12); }
      if(col[i]==-1||col[i]==0){ OL[no++]=L[i]; }
      if(col[i]==1){ h1r|=g.rows[i]; h1c|=g.cols[i]; }
      if(col[i]==2){ h2r|=g.rows[i]; h2c|=g.cols[i]; }
      if(col[i]==2||col[i]==-1){ T2[n2++]=L[i]; }
      if(col[i]==1||col[i]==-1){ T2[n2++]=L[i]; T2[n2++]=L[i]; } }
    bool ok=true;
    if(h1r && !tightTarget(U1,n1,h1r,h1c)) ok=false;
    if(ok && h2r && !tightTarget(T2,n2,h2r,h2c)) ok=false;
    if(ok){ u32 w=E|(I<<12); for(int q=0;q<4;q++) OL[no++]=w; if(!cover(OL,no)||!tightOK(OL,no)) ok=false; }
    if(ok) return true;
  }
  return false;
}
static bool k2OK(const u32*L,int n){
  if(!cover(L,n)) return false;
  if(k1OK(L,n)) return true;
  for(int u=0;u<n;u++){ u32 M2[40]; memcpy(M2,L,4*n); M2[n]=L[u]; if(k1OK(M2,n+1)) return true; }
  if(gateTest(L,n,3)) return true;
  if(twoGates(L,n)) return true;
  return false;
}
static inline void canon(St&s){
  sort(s.w,s.w+s.n);
  if(!USESYM) return;
  St best=s;
  for(int g=1;g<4;g++){ St t; t.n=s.n; for(int i=0;i<s.n;i++) t.w[i]=perm(g,s.w[i]); sort(t.w,t.w+t.n); if(lessSt(t,best)) best=t; }
  s=best; }
static u64 hashSt(const St&s){ u64 h=1469598103934665603ULL^s.n; for(int i=0;i<s.n;i++){ h^=s.w[i]; h*=1099511628211ULL; h^=h>>29; } return h; }
int main(int argc,char**argv){
  int S0=argc>1?atoi(argv[1]):14; int rootmode=argc>2?atoi(argv[2]):10; USESYM=argc>3?atoi(argv[3]):1; u64 cap=argc>4?atoll(argv[4]):200000000ULL; TEST=argc>5?atoi(argv[5]):1; CG=argc>6?atoi(argv[6]):1; DOMMODE=argc>7?atoi(argv[7]):0; K1MODE=argc>8?atoi(argv[8]):1; K2MODE=argc>9?atoi(argv[9]):1;
  for(int g=0;g<4;g++)for(int b=0;b<3;b++)for(int v=0;v<256;v++){u32 x=0;for(int k=0;k<8;k++)if((v>>k)&1)x|=1u<<RP[g][8*b+k];PT[g][b][v]=x;}
  vector<St> cur; { St r; memset(&r,0,sizeof r); r.n=rootmode; for(int i=0;i<rootmode;i++) r.w[i]=BASE[i]; canon(r); cur.push_back(r); }
  if(rootmode==0){ cur.clear(); for(int n:{9,10}){ St r; memset(&r,0,sizeof r); r.n=n; for(int i=0;i<n;i++) r.w[i]=BASE[i]; canon(r); cur.push_back(r);} }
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
            if(DOMMODE==0){ for(int k=0;k<10&&!bad;k++) if(dominated(w,BASE[k])) bad=true;
            for(int k=0;k<n&&!bad;k++) if(dominated(w,L.w[k])) bad=true; } else { if(dominated(w,a)||dominated(w,b)) bad=true; }
            if(bad) continue;
            trans++;
            for(int kf=0;kf<4;kf++){
              int ka=kf&1, kb=kf>>1; int n2=n-2+1+ka+kb;
              if(n2>s) continue; // need |L'| <= (s-1)+1
              St t; t.n=n2; int m=0; for(int k=0;k<n;k++){ if(k==i&&!ka) continue; if(k==j&&!kb) continue; t.w[m++]=L.w[k]; } t.w[m++]=w;
              if(n2==1){ if(w==T){ found++; printf("FOUND at s=%d\n",s); fflush(stdout);} continue; }
              if(!cover(t.w,n2)) continue;
              if(s-1==0) continue;
              { int K2=s-n2; if(TEST&&K2==0&&!tightOK(t.w,n2)) continue; if(CG&&K2==1&&!k1OK(t.w,n2)) continue; if(K2MODE&&K2==2&&!k2OK(t.w,n2)) continue; }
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
