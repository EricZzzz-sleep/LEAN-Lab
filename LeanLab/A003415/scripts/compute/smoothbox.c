// Exhaustive check: no cycle of n -> n' whose elements are all S-smooth, S = first r primes.
// By U-A Thm 4 every cycle element (other than fixed points p^p) has v_p(n) < p for all p,
// so such a cycle lies in the finite box B_S = { prod p^e_p : 0 <= e_p < p }.
// For n in B_S with support T: n' = n0 * A, n0 = prod_{p in T} p^(e_p - 1),
//   A = sum_{p in T} e_p * prod_{q in T, q != p} q   (exact, 128-bit).
// We follow each orbit from s while it stays in B_S and never drops below s (s = cycle minimum).
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <omp.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static const int PR[]={2,3,5,7,11,13,17,19,23,29,31,37,41,43};
int r;
// returns 1 if next state in box, writes exps to g
static int step(const int*e,int*g){
  u128 A=0; int any=0;
  for(int i=0;i<r;i++){ if(!e[i]) continue; any=1; u128 t=e[i];
     for(int j=0;j<r;j++) if(j!=i && e[j]) t*=PR[j]; A+=t; }
  if(!any) return 0;
  for(int i=0;i<r;i++){ g[i]= e[i]? e[i]-1:0; while(A%PR[i]==0){A/=PR[i]; g[i]++;} if(g[i]>=PR[i]) return 0; }
  return A==1;
}
int main(int argc,char**argv){
  r=atoi(argv[1]); u64 N=1; for(int i=0;i<r;i++) N*=PR[i];
  double lg[16]; for(int i=0;i<r;i++) lg[i]=log((double)PR[i]);
  u64 cyc=0, capped=0, inbox_edges=0, maxlen=0;
  #pragma omp parallel for schedule(dynamic,1<<16) reduction(+:cyc,capped,inbox_edges) reduction(max:maxlen)
  for(u64 idx=1; idx<N; idx++){
    int e[16],x[16],y[16]; u64 t=idx; for(int i=0;i<r;i++){ e[i]=t%PR[i]; t/=PR[i]; x[i]=e[i]; }
    double L0=0; for(int i=0;i<r;i++) L0+=e[i]*lg[i];
    u64 len=0;
    while(1){
      if(!step(x,y)) break;
      if(len==0) inbox_edges++;
      len++;
      double L=0; int same=1; for(int i=0;i<r;i++){ L+=y[i]*lg[i]; if(y[i]!=e[i]) same=0; }
      if(same){ cyc++;
        #pragma omp critical
        { printf("CYCLE start exps:"); for(int i=0;i<r;i++) printf(" %d",e[i]); printf(" len=%llu\n",len); fflush(stdout);} break; }
      if(L < L0 - 1e-9) break;
      if(len>100000){ capped++; break; }
      for(int i=0;i<r;i++) x[i]=y[i];
    }
    if(len>maxlen) maxlen=len;
  }
  printf("SUMMARY r=%d pmax=%d box=%llu in_box_edges=%llu cycles=%llu capped=%llu max_orbit_steps=%llu\n",r,PR[r-1],N,inbox_edges,cyc,capped,maxlen);
}
