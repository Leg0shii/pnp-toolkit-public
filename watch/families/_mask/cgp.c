// CGP search: mask circuits on the one-a-side promise. usage: cgp n mask k seconds [seed] [andor_only]
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <time.h>
typedef uint64_t u64;
static u64 s[2];
static inline u64 rnd(){u64 a=s[0],b=s[1];s[0]=b;a^=a<<23;s[1]=a^b^(a>>17)^(b>>26);return s[1]+b;}
int n,K,NI,nops; u64 M,FULL; 
typedef struct{int op[40],a[40],b[40];}G;
u64 val[80];
static inline int fit(G*g,int*outp){
  int best=99,bo=0;
  for(int i=0;i<K;i++){u64 x=val[g->a[i]],y=val[g->b[i]],r;
    r=g->op[i]==0?(x&y):g->op[i]==1?(x|y):(FULL^x); val[NI+i]=r;}
  // output must be last gate so that all... allow any gate
  for(int i=0;i<K;i++){int d=__builtin_popcountll(val[NI+i]^M); if(d<best){best=d;bo=i;}}
  *outp=bo; return best;
}
void rg(G*g,int i){g->op[i]=rnd()%nops;g->a[i]=rnd()%(NI+i);g->b[i]=rnd()%(NI+i);}
int main(int c,char**v){
  n=atoi(v[1]);M=strtoull(v[2],0,10);K=atoi(v[3]);double T=atof(v[4]);
  u64 seed=c>5?strtoull(v[5],0,10):1; nops=(c>6&&atoi(v[6]))?2:3;
  s[0]=seed*0x9E3779B97F4A7C15ULL+1;s[1]=seed^0xD1B54A32D192ED03ULL; for(int i=0;i<20;i++)rnd();
  NI=2*n;FULL=(n*n==64)?~0ULL:((1ULL<<(n*n))-1);
  for(int u=0;u<n;u++){u64 r=0;for(int w=0;w<n;w++)r|=1ULL<<(n*u+w);val[u]=r;}
  for(int w=0;w<n;w++){u64 r=0;for(int u=0;u<n;u++)r|=1ULL<<(n*u+w);val[n+w]=r;}
  clock_t t0=clock(); G cur,nx; int out; u64 it=0;
  while(1){
    for(int i=0;i<K;i++)rg(&cur,i);
    int f=fit(&cur,&out); u64 stall=0;
    while(stall<2000000){
      it++; nx=cur; int nm=1+rnd()%3;
      for(int j=0;j<nm;j++){int i=rnd()%K; int w=rnd()%3; if(w==0)nx.op[i]=rnd()%nops; else if(w==1)nx.a[i]=rnd()%(NI+i); else nx.b[i]=rnd()%(NI+i);}
      int o2; int f2=fit(&nx,&o2);
      if(f2<=f){ if(f2<f)stall=0; else stall++; cur=nx;f=f2;out=o2;} else stall++;
      if(f==0){
        fit(&cur,&out);
        // prune unused gates
        int used[80]={0}; used[NI+out]=1;
        for(int i=out;i>=0;i--) if(used[NI+i]){used[cur.a[i]]=1; if(cur.op[i]!=2)used[cur.b[i]]=1;}
        int map[80],cnt=0; for(int i=0;i<NI;i++)map[i]=i;
        printf("{\"gates\":[");
        for(int i=0;i<=out;i++) if(used[NI+i]){map[NI+i]=NI+cnt; printf("%s[%d,%d,%d]",cnt?",":"",cur.op[i],map[cur.a[i]],cur.op[i]==2?map[cur.a[i]]:map[cur.b[i]]);cnt++;}
        printf("],\"out\":%d,\"size\":%d,\"iters\":%llu,\"sec\":%.2f}\n",NI+cnt-1,cnt,(unsigned long long)it,(double)(clock()-t0)/CLOCKS_PER_SEC);
        return 0;}
      if((it&0xffff)==0 && (double)(clock()-t0)/CLOCKS_PER_SEC>T){printf("{\"fail\":1,\"iters\":%llu}\n",(unsigned long long)it);return 1;}
    }
  }
}
