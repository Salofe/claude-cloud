// pent_stats.c -- statistics for the "pentagonal family" idea for Erdos 396, k = 17.
// Family: n = (m^2 - 1)/24 with gcd(m,6)=1.  Then n - i = (m^2 - (1+24 i))/24 and for
// i in {0,1,2,5,7,12,15} (generalized pentagonal numbers, 1+24i = s^2) this factors as
// (m - s)(m + s)/24 with s in {1,5,7,11,13,17,19}: 7 of the 18 shifts are "structured".
// This program measures, for m in a range, how often each shift passes the Kummer test
// restricted to primes >= 19:  for every prime p >= 19 with p^e || n-i, carries(n+n base p) >= e.
// It also measures a baseline on generic n of the same size.
// usage: pent_stats M0 COUNT
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned long long u64;
static u64 *primes; static int np;
static void mkprimes(u64 lim){ char *s=calloc(lim+1,1); primes=malloc(sizeof(u64)*(lim/8+1000)); np=0;
  for(u64 i=2;i<=lim;i++){ if(!s[i]){ primes[np++]=i; for(u64 j=i*i;j<=lim;j+=i) s[j]=1; } } free(s); }
static u64 mulmod(u64 a,u64 b,u64 m){ return (u64)((unsigned __int128)a*b%m); }
static u64 powmod(u64 a,u64 e,u64 m){ u64 r=1; a%=m; while(e){ if(e&1) r=mulmod(r,a,m); a=mulmod(a,a,m); e>>=1; } return r; }
static int isprime(u64 n){ if(n<2) return 0; static const u64 b[7]={2,3,5,7,11,13,17};
  for(int i=0;i<7;i++){ if(n%b[i]==0) return n==b[i]; }
  u64 d=n-1; int s=0; while(!(d&1)){d>>=1;s++;}
  static const u64 w[7]={2,325,9375,28178,450775,9780504,1795265022ULL};
  for(int i=0;i<7;i++){ u64 a=w[i]%n; if(!a) continue; u64 x=powmod(a,d,n); if(x==1||x==n-1) continue; int ok=0;
    for(int r=1;r<s;r++){ x=mulmod(x,x,n); if(x==n-1){ok=1;break;} } if(!ok) return 0; }
  return 1; }
static int carries(u64 n,u64 p){ int c=0,cnt=0; while(n){ u64 d=n%p; if(2*d+c>=p){c=1;cnt++;} else c=0; n/=p; } return cnt; }
// returns 1 if N = n - i passes for all primes >= 19 (w.r.t. carries of n)
static int pass_big(u64 N,u64 n){
  u64 c=N; static const u64 sm[7]={2,3,5,7,11,13,17};
  for(int t=0;t<7;t++) while(c%sm[t]==0) c/=sm[t];
  if(c>1 && isprime(c)) return carries(n,c)>=1;
  for(int k=7;k<np;k++){ u64 p=primes[k]; if(p*p>c) break;
    if(c%p==0){ int e=0; while(c%p==0){c/=p;e++;} if(carries(n,p)<e) return 0;
      if(c>1 && isprime(c)) return carries(n,c)>=1; } }
  if(c>1){ if(carries(n,c)<1) return 0; }
  return 1; }
int main(int argc,char**argv){
  u64 M0=strtoull(argv[1],0,10), CNT=strtoull(argv[2],0,10);
  mkprimes(40000000ULL);
  long pass[18]={0}; long tot=0; long allS=0; long hist[12]={0}; long histS[8]={0};
  long pairU=0, pairUexp_num=0; long allS_and[12]={0};
  static const int structured[18]={1,1,1,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0};
  for(u64 m=M0|1; tot<(long)CNT; m+=2){ if(m%3==0) continue; tot++;
    u64 n=(m*m-1)/24; int ps[18]; int cs=0,cu=0;
    for(int i=0;i<18;i++){ ps[i]=pass_big(n-i,n); pass[i]+=ps[i]; if(structured[i]) cs+=ps[i]; else cu+=ps[i]; }
    histS[cs]++; hist[cu]++; if(cs==7){ allS++; allS_and[cu]++; }
    if(ps[3]&&ps[4]) pairU++; }
  printf("family n=(m^2-1)/24, m from %llu, samples %ld\n",M0,tot);
  for(int i=0;i<18;i++) printf("shift %2d %s pass %.4f\n",i,structured[i]?"S":"U",(double)pass[i]/tot);
  printf("all 7 structured pass: %.5f\n",(double)allS/tot);
  printf("hist #structured passing:"); for(int k=0;k<8;k++) printf(" %ld",histS[k]); printf("\n");
  printf("hist #unstructured passing:"); for(int k=0;k<12;k++) printf(" %ld",hist[k]); printf("\n");
  printf("given all structured pass, hist #unstructured:"); for(int k=0;k<12;k++) printf(" %ld",allS_and[k]); printf("\n");
  printf("pair (3,4) both pass: %.5f  vs product %.5f\n",(double)pairU/tot,(double)pass[3]/tot*(double)pass[4]/tot);
  // baseline: generic n near the same size (consecutive windows n..n-17 for stride)
  long bp[18]={0}; long bt=0; u64 n0=(M0*M0-1)/24+12345;
  for(u64 n=n0; bt<(long)(CNT/4); n+=1000003ULL){ bt++; for(int i=0;i<18;i++) bp[i]+=pass_big(n-i,n); }
  double avg=0; for(int i=0;i<18;i++) avg+=(double)bp[i]/bt; avg/=18;
  printf("baseline generic n: mean per-shift pass %.4f (samples %ld)\n",avg,bt);
  return 0; }
