#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define MAXK 12
#define MAXM 8000
int K, L[MAXK+1], M;
int e[MAXK+1][4096];
long long D[MAXK+1][MAXM+1];
long long nodes, budget; int best;
static inline int ev(int k,int j){ return j==0?1:e[k][(j-1)%L[k]]; }
static unsigned long long rs=88172645463325252ULL;
static inline unsigned long long rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return rs; }
static long long coefm(int m){
  for(int k=1;k<=K;k++){
    long long s=0;
    for(int j=0;k*j<=m;j++){ s += (long long)ev(k,j)*D[k-1][m-k*j]; }
    D[k][m]=s;
  }
  return D[K][m];
}
int dfs(int m){
  if(++nodes>budget) return -1;
  if(m>best) best=m;
  if(m>M) return 1;
  int fk[MAXK],nf=0;
  for(int k=1;k<=K;k++) if(m%k==0){ int j=m/k; if(j>=1 && j<=L[k]) fk[nf++]=k; }
  D[0][m]=0;
  int n=1<<nf; int start=rnd()%n;
  for(int t=0;t<n;t++){
    int mask=(start+t)%n; if(rnd()&1) mask=(start+n-t)%n; // pseudo random order
    for(int i=0;i<nf;i++) e[fk[i]][m/fk[i]-1] = (mask>>i&1)? -1:1;
    long long c=coefm(m);
    if(c>=-1&&c<=1){ int r=dfs(m+1); if(r!=0) return r; }
  }
  return 0;
}
int main(int argc,char**argv){
  K=atoi(argv[1]); M=atoi(argv[2]); budget=atoll(argv[3]); int iters=atoi(argv[4]); rs^=atoll(argv[5])*2654435761ULL;
  int Lfix[MAXK+1]; int nfix=argc-6; for(int i=0;i<nfix;i++) Lfix[i+1]=atoi(argv[6+i]);
  int S[]={1,2,3,4,6,8,12,24}; int Ls1[]={840,1680,2520,840,1680,2520,420,1260,5040,2520};
  int gbest=0;
  for(int it=0;it<iters;it++){
    for(int k=1;k<=K;k++){ if(k<=nfix && Lfix[k]>0) L[k]=Lfix[k]; else L[k]= (k==1)? Ls1[rnd()%10] : S[rnd()%8]; }
    D[0][0]=1; for(int k=1;k<=K;k++) D[k][0]=1;
    nodes=0; best=0;
    int r=dfs(1);
    if(best>gbest){gbest=best; fprintf(stderr,"it %d best %d L:",it,best); for(int k=1;k<=K;k++) fprintf(stderr," %d",L[k]); fprintf(stderr,"\n");}
    if(r==1){ printf("FOUND K=%d\n",K); for(int k=1;k<=K;k++){printf("k=%d L=%d: 1|",k,L[k]); for(int j=0;j<L[k];j++) printf("%c",e[k][j]>0?'+':'-'); printf("\n");} fflush(stdout); return 0; }
  }
  return 0;
}
