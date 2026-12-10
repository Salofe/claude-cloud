#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned long long u64;
int main(int argc,char**argv){
  long N=atol(argv[1]);
  uint32_t *lp=calloc(N+3,4);
  for(long i=2;i<=N+2;i++) if(!lp[i]) for(long j=i;j<=N+2;j+=i) if(!lp[j]) lp[j]=i;
  lp[1]=1; lp[0]=0;
  // A079390: a(n)=minFac n * minFac(n+1)*minFac(n+2); Nat.minFac 1 = 1, minFac 0 = 2
  u64 best=0; // max over m in [1,n-1]
  long bad=0;
  for(long n=1;n<=N;n++){
    u64 a=(u64)lp[n]*lp[n+1]*lp[n+2];
    int rec = (a>best);
    if(n>2){ int tw = (lp[n]==n && lp[n+2]==n+2);
      if(rec!=tw){ printf("A079390 mismatch n=%ld rec=%d twin=%d\n",n,rec,tw); if(++bad>10) return 0; } }
    if(a>best) best=a;
  }
  // A127977 race: evil (even popcount) primes vs odious primes, counts up to n
  long ev=0,od=0; long minmargin=1<<30, at=0;
  for(long n=0;n<=N;n++){
    if(n>=2 && lp[n]==n){ if(__builtin_popcountll(n)%2==0) ev++; else od++; }
    if(n!=5 && n!=6){ long m=od-ev; if(m<0){printf("A127977 FAIL n=%ld ev=%ld od=%ld\n",n,ev,od); return 0;} if(n>100 && m<minmargin){minmargin=m;at=n;} }
  }
  printf("done; A127977 min margin beyond 100: %ld at %ld\n",minmargin,at);
}
