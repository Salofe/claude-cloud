#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64;
u64 gcd(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
int isp(u64 n){if(n<2)return 0;if(n%2==0)return n==2;for(u64 d=3;d*d<=n;d+=2)if(n%d==0)return 0;return 1;}
int main(int argc,char**argv){
  u64 N=strtoull(argv[1],0,10);
  // A166945: a(1)=2, a(n)=a(n-1)+gcd(n or n-2 if even? ) per Lean: n+2 index: gcd(if Even(n+2) then n+2 else n, a(n+1))
  // index m=n+2: a(m)=a(m-1)+gcd(if m even then m else m-2, a(m-1))
  u64 a=2, best=0; 
  for(u64 m=2;m<=N;m++){ u64 g=gcd((m%2==0)?m:m-2, a); u64 d=g; a+=g; if(d>best){best=d; if(d>5 && !(isp(d)&&isp(d-2))) printf("A166945 FAIL m=%llu d=%llu\n",m,d); }}
  printf("A166945 last record %llu\n",best);
  // A167495: a(m) = a(m-1)+gcd(m,a) if m odd else a(m-1)+gcd(m-2,a)
  a=2; best=0;
  for(u64 m=2;m<=N;m++){ u64 g = (m%2==1)? gcd(m,a) : gcd(m-2,a); a+=g; if(g>best){best=g; if(g>3 && !(isp(g)&&isp(g-2))) printf("A167495 FAIL m=%llu d=%llu\n",m,g);} }
  printf("A167495 last record %llu\n",best);
}
