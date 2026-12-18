// Search for cycles of the arithmetic derivative whose MINIMUM element n lies in [lo, hi).
// For each n: if some p^p | n (n != p^p) the orbit is strictly increasing forever (U-A Thm 4) -> skip.
// Else iterate x -> x' (full factorization, Pollard rho for large x) until
//   x == n (cycle!), x' < n (n not cycle min), x hits a p^p multiple (diverges), x==0.
// If x exceeds 2^62 or too many steps: record as unresolved.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 mulmod(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powmod(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulmod(r,a,m);a=mulmod(a,a,m);e>>=1;}return r;}
static int isprime(u64 n){ if(n<2)return 0; static const u64 sp[]={2,3,5,7,11,13,17,19,23,29,31,37};
  for(int i=0;i<12;i++){if(n%sp[i]==0)return n==sp[i];}
  u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){u64 a=sp[i];u64 x=powmod(a,d,n);if(x==1||x==n-1)continue;int ok=0;
    for(int r=1;r<s;r++){x=mulmod(x,x,n);if(x==n-1){ok=1;break;}} if(!ok)return 0;} return 1;}
static u64 gcdu(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
static u64 rho(u64 n){ if(n%2==0)return 2; for(u64 c=1;;c++){u64 x=2,y=2,d=1,q=1,ys=2; u64 m=128; u64 r=1;
   do{ x=y; for(u64 i=0;i<r;i++) y=(mulmod(y,y,n)+c)%n; u64 k=0;
      do{ ys=y; for(u64 i=0;i<m && i<r-k;i++){ y=(mulmod(y,y,n)+c)%n; q=mulmod(q, x>y?x-y:y-x, n);} d=gcdu(q,n); k+=m;}while(k<r && d==1);
      r<<=1;}while(d==1);
   if(d==n){ do{ ys=(mulmod(ys,ys,n)+c)%n; d=gcdu(x>ys?x-ys:ys-x,n);}while(d==1);}
   if(d!=n) return d; } }
// collect prime factors (with multiplicity) into array
static int nf; static u64 fs[128];
static void fac(u64 n){ if(n==1)return; if(isprime(n)){fs[nf++]=n;return;} u64 d=rho(n); fac(d); fac(n/d);}
static const u64 pp[]={4ULL,27ULL,3125ULL,823543ULL,285311670611ULL,302875106592253ULL};
// derivative of x via full factorization; returns 0 and sets *bad=1 if p^p|x (x!=p^p), *ovf on overflow
static u64 deriv_full(u64 x,int*bad,int*ovf){
  *bad=0;*ovf=0; if(x<2) return 0;
  nf=0; u64 y=x; static const u64 small[]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47};
  for(int i=0;i<15;i++) while(y%small[i]==0){fs[nf++]=small[i];y/=small[i];}
  for(u64 p=53;p<1000 && p*p<=y;p+=2) while(y%p==0){fs[nf++]=p;y/=p;}
  fac(y);
  // group
  u128 D=0; 
  for(int i=0;i<nf;i++){ u64 p=fs[i]; int e=0; if(p==0)continue; for(int j=i;j<nf;j++) if(fs[j]==p){e++; if(j>i) fs[j]=0;}
     if((u64)e>=p){ if(!(nf==e)) {*bad=1;return 0;} }
     D += (u128)(x/p)*e; }
  if(D>>62){*ovf=1;return 0;}
  return (u64)D;
}
int main(int argc,char**argv){
  u64 lo=strtoull(argv[1],0,10), hi=strtoull(argv[2],0,10);
  u64 SEG=1<<22; u64 sq=(u64)sqrtl((long double)hi)+2;
  // small primes
  char*isc=calloc(sq+1,1); u64*pr=malloc(sizeof(u64)*(sq/2+10)); int np=0;
  for(u64 i=2;i<=sq;i++) if(!isc[i]){pr[np++]=i; for(u64 j=i*i;j<=sq;j+=i) isc[j]=1;}
  u64*rem=malloc(8*SEG),*F=malloc(8*SEG),*Dd=malloc(8*SEG); unsigned char*bad=malloc(SEG);
  u64 cnt_pp=0,cnt_down=0,cnt_iter=0,cnt_div=0,cnt_unres=0,cnt_fixed=0,cnt_cycle=0,maxsteps=0; u64 maxpeak=0, maxpeak_n=0;
  long double sumsteps=0;
  for(u64 L=(lo<2?2:lo); L<hi; L+=SEG){
    u64 R=L+SEG; if(R>hi)R=hi; u64 S=R-L;
    for(u64 i=0;i<S;i++){rem[i]=L+i;F[i]=1;Dd[i]=0;bad[i]=0;}
    for(int k=0;k<np;k++){ u64 p=pr[k]; if(p*p>=R) break; u64 st=((L+p-1)/p)*p;
      for(u64 m=st;m<R;m+=p){ u64 i=m-L; int e=0; while(rem[i]%p==0){rem[i]/=p;e++;}
        u64 pe=1; for(int t=0;t<e;t++) pe*=p;
        if((u64)e>=p) bad[i]=1;
        // (F p^e)' = F' p^e + F e p^(e-1)
        Dd[i]=Dd[i]*pe + F[i]*(u64)e*(pe/p); F[i]*=pe; } }
    for(u64 i=0;i<S;i++){ u64 n=L+i; u64 d;
      if(rem[i]>1){ d=Dd[i]*rem[i]+F[i]; if(rem[i]>=2 && 0){} } else d=Dd[i];
      if(bad[i]){ if(d==n){cnt_fixed++; printf("fixed %llu\n",n);} else cnt_pp++; continue; }
      if(d<n){cnt_down++;continue;}
      if(d==n){cnt_fixed++; printf("fixed %llu\n",n); continue;}
      cnt_iter++;
      u64 x=d; u64 steps=1; u64 peak=x; int status=0;
      while(1){
        if(x==n){status=3;break;}
        int b,o; u64 y=deriv_full(x,&b,&o);
        if(b){status=1;break;} if(o){status=2;break;}
        steps++; if(y<n){status=4;break;}
        if(y==x){status=5;break;} // fixed point p^p >= n reached, n not on it
        x=y; if(x>peak)peak=x; if(steps>2000){status=2;break;}
      }
      if(steps>maxsteps)maxsteps=steps; sumsteps+=steps;
      if(peak>maxpeak){maxpeak=peak;maxpeak_n=n;}
      if(status==3){cnt_cycle++; printf("CYCLE min=%llu steps=%llu\n",n,steps); fflush(stdout);}
      else if(status==2){cnt_unres++; printf("UNRESOLVED %llu last=%llu steps=%llu\n",n,x,steps); fflush(stdout);}
      else if(status==1) cnt_div++;
    }
  }
  printf("SUMMARY lo=%llu hi=%llu pp_mult=%llu first_step_down=%llu iterated=%llu ->diverge_pp=%llu unresolved=%llu fixed=%llu CYCLES=%llu maxsteps=%llu meansteps=%.3Lf maxpeak=%llu(n=%llu)\n",
    lo,hi,cnt_pp,cnt_down,cnt_iter,cnt_div,cnt_unres,cnt_fixed,cnt_cycle,maxsteps,cnt_iter?sumsteps/cnt_iter:0,maxpeak,maxpeak_n);
}
