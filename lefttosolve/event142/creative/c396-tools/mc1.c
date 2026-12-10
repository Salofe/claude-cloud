// Monte Carlo: pass rates of shifts in the pentagonal family n = t(3t-1)/2 + c  (and random n for control)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static inline u64 mulmod(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powmod(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulmod(r,a,m);a=mulmod(a,a,m);e>>=1;}return r;}
static int isprime(u64 n){ if(n<2)return 0; static const u64 sp[]={2,3,5,7,11,13,17,19,23,29,31,37};
  for(int i=0;i<12;i++){ if(n%sp[i]==0) return n==sp[i]; }
  u64 d=n-1; int s=0; while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){ u64 x=powmod(sp[i],d,n); if(x==1||x==n-1) continue; int ok=0; for(int r=1;r<s;r++){ x=mulmod(x,x,n); if(x==n-1){ok=1;break;} } if(!ok) return 0; }
  return 1; }
static u64 gcd(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
static u64 rs=88172645463325252ULL; static u64 rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static u64 rho(u64 n){ if(!(n&1)) return 2; while(1){ u64 c=rnd()%(n-1)+1,x=rnd()%n,y=x,d=1; u64 q=1; int cnt=0;
   while(d==1){ x=(mulmod(x,x,n)+c)%n; y=(mulmod(y,y,n)+c)%n; y=(mulmod(y,y,n)+c)%n; u64 df=x>y?x-y:y-x; if(df==0){d=n;break;} q=mulmod(q,df,n); if(++cnt==64){ d=gcd(q,n); cnt=0; if(d==0) d=n; } }
   if(d!=n && d!=1) return d; if(d==n){ // retry simple
     c=rnd()%(n-1)+1; x=rnd()%n; y=x; d=1; while(d==1){ x=(mulmod(x,x,n)+c)%n; y=(mulmod(y,y,n)+c)%n; y=(mulmod(y,y,n)+c)%n; d=gcd(x>y?x-y:y-x,n);} if(d!=n) return d; } } }
static int nf; static u64 fp[64]; static int fe[64];
static void addf(u64 p){ for(int i=0;i<nf;i++) if(fp[i]==p){fe[i]++;return;} fp[nf]=p;fe[nf]=1;nf++; }
static void fac(u64 n){ if(n==1) return; if(isprime(n)){addf(n);return;} u64 d=rho(n); fac(d); fac(n/d); }
static void factor(u64 n){ nf=0; static const int sp[]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97};
  for(int i=0;i<25;i++) while(n%sp[i]==0){addf(sp[i]);n/=sp[i];} fac(n); }
// carries of p in n+n
static int carries(u64 p,u64 n){ int c=0; u128 q=p; while(q<=(u128)2*n){ if(q<=(u128)2*(n%(u64)q)) c++; q*=p; } return c; }
// does shift m=n-i pass, counting only primes > 17 (each divides only one shift); small primes handled globally
static int shift_ok_big(u64 n,u64 m){ factor(m); for(int i=0;i<nf;i++){ if(fp[i]<=17) continue; if(carries(fp[i],n)<fe[i]) return 0; } return 1; }
int main(int argc,char**argv){ double T=atof(argv[1]); long N=atol(argv[2]); int c=atoi(argv[3]); int mode=atoi(argv[4]); // mode 0 pentagonal, 1 random n
  static const int pent[7]={0,1,2,5,7,12,15};
  long cnt[18]={0}; long allsplit=0, allgen=0, all=0; long nsplitpass_hist[8]={0}; long both=0;
  long cntA[18]={0},cntB[18]={0};
  for(long it=0;it<N;it++){ u64 t=(u64)T+rnd()%(u64)T; u64 n= mode==0 ? t*(3*t-1)/2+c : (u64)(1.5*T*T)+rnd()%(u64)(1.5*T*T);
    int ok[18]; int ns=0,ng=0; 
    for(int i=0;i<18;i++){ ok[i]=shift_ok_big(n,n-i); cnt[i]+=ok[i]; }
    for(int i=0;i<18;i++){ int issplit=0; for(int j=0;j<7;j++) if(pent[j]+c==i) issplit=1; if(issplit) ns+=ok[i]; else ng+=ok[i]; }
    nsplitpass_hist[ns]++; if(ns==7) allsplit++; if(ng==11) allgen++; if(ns==7&&ng==11) all++;
  }
  printf("T=%.3g N=%ld c=%d mode=%d\n",T,N,c,mode);
  double prod_s=1,prod_g=1; for(int i=0;i<18;i++){ int issplit=0; for(int j=0;j<7;j++) if(pent[j]+c==i) issplit=1; double r=(double)cnt[i]/N; printf(" i=%2d %s rate=%.4f\n",i,issplit?"SPLIT":"gen  ",r); if(issplit) prod_s*=r; else prod_g*=r; }
  printf("prod split=%.3e prod gen=%.3e product=%.3e ; observed all-7-split rate=%.3e (%ld) ; hist:",prod_s,prod_g,prod_s*prod_g,(double)allsplit/N,allsplit);
  for(int i=0;i<8;i++) printf(" %ld",nsplitpass_hist[i]); printf("\n"); return 0; }
