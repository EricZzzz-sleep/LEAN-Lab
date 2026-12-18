// Faster version of smoothbox.c (same check): inner loop over the exponent of the largest prime,
// A computed incrementally, divisibility tested with 64-bit modular inverses.
// Only states whose image lies in the box are followed with the exact step() of smoothbox.c.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <omp.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static const int PR[]={2,3,5,7,11,13,17,19,23,29,31,37,41,43};
int r; u64 INV[16], LIM[16];
static int step(const int*e,int*g){
  u128 A=0; int any=0;
  for(int i=0;i<r;i++){ if(!e[i]) continue; any=1; u128 t=e[i];
     for(int j=0;j<r;j++) if(j!=i && e[j]) t*=PR[j]; A+=t; }
  if(!any) return 0;
  for(int i=0;i<r;i++){ g[i]= e[i]? e[i]-1:0; while(A%PR[i]==0){A/=PR[i]; g[i]++;} if(g[i]>=PR[i]) return 0; }
  return A==1;
}
// is n' (for exps e, with A given) inside the box?  fast test
static inline int inbox_fast(u64 A,const int*e){
  for(int i=0;i<r;i++){ int g=e[i]?e[i]-1:0;
    if(i==0){ int z=__builtin_ctzll(A); A>>=z; g+=z; }
    else while(A*INV[i]<=LIM[i]){ A*=INV[i]; g++; }
    if(g>=PR[i]) return 0; }
  return A==1;
}
int main(int argc,char**argv){
  r=atoi(argv[1]);
  for(int i=1;i<r;i++){ u64 p=PR[i], x=p; for(int k=0;k<6;k++) x*=2-p*x; INV[i]=x; LIM[i]=(~0ULL)/p; }
  u64 Nout=1; for(int i=0;i<r-1;i++) Nout*=PR[i]; int pl=PR[r-1];
  double lg[16]; for(int i=0;i<r;i++) lg[i]=log((double)PR[i]);
  u64 cyc=0,capped=0,edges=0,maxlen=0;
  #pragma omp parallel for schedule(dynamic,4096) reduction(+:cyc,capped,edges) reduction(max:maxlen)
  for(u64 o=0;o<Nout;o++){
    int e[16]; u64 t=o; for(int i=0;i<r-1;i++){ e[i]=t%PR[i]; t/=PR[i]; }
    u64 A1=0, P1=1; int any=0;
    for(int i=0;i<r-1;i++) if(e[i]){ any=1; P1*=PR[i]; }
    for(int i=0;i<r-1;i++) if(e[i]) A1+= (u64)e[i]*(P1/PR[i]);
    for(int el=0; el<pl; el++){
      e[r-1]=el; u64 A;
      if(el==0){ if(!any) continue; A=A1; } else A=A1*pl + (u64)el*P1;
      if(!inbox_fast(A,e)) continue;
      // exact follow-up (rare)
      int x[16],y[16]; for(int i=0;i<r;i++) x[i]=e[i];
      double L0=0; for(int i=0;i<r;i++) L0+=e[i]*lg[i];
      u64 len=0;
      while(1){
        if(!step(x,y)) break;
        if(len==0) edges++;
        len++;
        double L=0; int same=1; for(int i=0;i<r;i++){ L+=y[i]*lg[i]; if(y[i]!=e[i]) same=0; }
        if(same){ cyc++;
          #pragma omp critical
          { printf("CYCLE start exps:"); for(int i=0;i<r;i++) printf(" %d",e[i]); printf(" len=%llu\n",len); fflush(stdout);} break; }
        if(L < L0-1e-9) break;
        if(len>100000){capped++;break;}
        for(int i=0;i<r;i++) x[i]=y[i];
      }
      if(len>maxlen) maxlen=len;
    }
  }
  u64 N=Nout*pl;
  printf("SUMMARY r=%d pmax=%d box=%llu in_box_edges=%llu cycles=%llu capped=%llu max_orbit_steps=%llu\n",r,PR[r-1],N,edges,cyc,capped,maxlen);
}
