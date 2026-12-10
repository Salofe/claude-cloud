#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char**argv){int N=atoi(argv[1]);int L=N*20;char*c=calloc(L,1);int*pr=malloc(sizeof(int)*N);int np=0;
for(int i=2;i<L&&np<N;i++){if(!c[i]){pr[np++]=i;for(long j=(long)i*i;j<L;j+=i)c[j]=1;}}
char*seen=malloc(N+1);
for(int n=2;n<=N;n++){ // residues P_k mod n for k=1..n-1, then P_n
  memset(seen,0,n);long r=1;
  for(int k=1;k<=n-1;k++){r=r*(pr[k-1]%n)%n;seen[r]=1;}
  long Pn=r*(pr[n-1]%n)%n; long neg=(n-Pn)%n;
  if(!seen[Pn]||!seen[neg]) printf("COUNTER n=%d Pn=%ld seen=%d negseen=%d\n",n,Pn,seen[Pn],seen[neg]);
}
printf("done %d\n",N);}
