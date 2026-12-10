#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
// phi and sigma sieve up to N; tests a160595 (composite n>6 with phi(n)/gcd(phi,n-1) <= 2)
// and a110074 (sigma(n) = 2n - 3 phi(phi(n)), composite n != 369)
typedef unsigned long long u64;
u64 gcd(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
int main(int argc,char**argv){
  long N=atol(argv[1]);
  uint32_t *phi=malloc((N+1)*4); u64 *sig=malloc((N+1)*8); char *comp=calloc(N+1,1);
  for(long i=0;i<=N;i++){phi[i]=i;sig[i]=0;}
  for(long i=2;i<=N;i++) if(phi[i]==i){ for(long j=i;j<=N;j+=i){phi[j]-=phi[j]/i; if(j>i)comp[j]=1;} }
  for(long d=1;d<=N;d++) for(long j=d;j<=N;j+=d) sig[j]+=d;
  for(long n=7;n<=N;n++){
    if(!comp[n]) continue;
    u64 g=gcd(phi[n],n-1); u64 num=phi[n]/g;
    if(num<=2) printf("A160595 n=%ld phi=%u num=%llu\n",n,phi[n],num);
  }
  for(long n=2;n<=N;n++){
    if(!comp[n]) continue;
    long long lhs=sig[n], rhs=2LL*n-3LL*phi[phi[n]];
    if(lhs==rhs) printf("A110074 n=%ld\n",n);
  }
  return 0;
}
