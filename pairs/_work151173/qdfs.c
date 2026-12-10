#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXK 12
#define MAXM 20000
int K, L[MAXK+1], M;
int e[MAXK+1][4096]; // e[k][j] for j<L[k]; -2 = unassigned
long long D[MAXK+1][MAXM+1];
long long nodes=0; int best=0;
static inline int ev(int k,int j){ return j==0?1:e[k][(j-1)%L[k]]; }
static long long coefm(int m){
  for(int k=1;k<=K;k++){
    long long s=0;
    for(int j=0;k*j<=m;j++){ s += (long long)ev(k,j)*D[k-1][m-k*j]; }
    D[k][m]=s;
  }
  return D[K][m];
}
int dfs(int m){
  nodes++;
  if(m>best){best=m;}
  if(nodes%100000000==0) fprintf(stderr,"nodes %lld best %d\n",nodes,best);
  if(m>M) return 1;
  int fk[MAXK],nf=0;
  for(int k=1;k<=K;k++) if(m%k==0){ int j=m/k; if(j>=1 && j<=L[k]) fk[nf++]=k; }
  D[0][m]=0;
  for(int mask=0;mask<(1<<nf);mask++){
    for(int i=0;i<nf;i++) e[fk[i]][m/fk[i]-1] = (mask>>i&1)? -1:1;
    long long c=coefm(m);
    if(c>=-1&&c<=1){ if(dfs(m+1)) return 1; }
  }
  return 0;
}
int main(int argc,char**argv){
  K=atoi(argv[1]); M=atoi(argv[2]);
  for(int k=1;k<=K;k++) L[k]=atoi(argv[2+k]);
  
  D[0][0]=1; for(int k=1;k<=K;k++) D[k][0]=1;
  int r=dfs(1);
  printf("K=%d result %d best %d nodes %lld\n",K,r,best,nodes);
  if(r) for(int k=1;k<=K;k++){printf("k=%d L=%d: ",k,L[k]); printf("1|"); for(int j=0;j<L[k];j++) printf("%c",e[k][j]>0?'+':'-'); printf("\n");}
  fflush(stdout);
}
