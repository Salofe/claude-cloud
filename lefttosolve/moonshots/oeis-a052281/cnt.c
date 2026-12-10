#include <stdlib.h>
#include <stdio.h>
#include <string.h>
int perms[24][4];
int np=0;
void gen(int k,int*used,int*cur){ if(k==4){memcpy(perms[np++],cur,16);return;} for(int i=0;i<4;i++) if(!used[i]){used[i]=1;cur[k]=i;gen(k+1,used,cur);used[i]=0;} }
int main(int argc,char**argv){
  int used[4]={0},cur[4]; gen(0,used,cur);
  int N=atoi(argv[1]);
  for(int n=0;n<=N;n++){
    long cnt=0; int M[4][4];
    // symmetric: diag d0..d3, off a01 a02 a03 a12 a13 a23
    for(int a01=0;a01<=n;a01++)for(int a02=0;a02+a01<=n;a02++)for(int a03=0;a03+a02+a01<=n;a03++){
      int d0=n-a01-a02-a03;
      for(int a12=0;a12+a01<=n;a12++)for(int a13=0;a13+a12+a01<=n;a13++){
        int d1=n-a01-a12-a13;
        for(int a23=0;a23+a02+a12<=n && a23+a03+a13<=n;a23++){
          int d2=n-a02-a12-a23, d3=n-a03-a13-a23;
          M[0][0]=d0;M[1][1]=d1;M[2][2]=d2;M[3][3]=d3;
          M[0][1]=M[1][0]=a01;M[0][2]=M[2][0]=a02;M[0][3]=M[3][0]=a03;
          M[1][2]=M[2][1]=a12;M[1][3]=M[3][1]=a13;M[2][3]=M[3][2]=a23;
          int ok=1;
          for(int s=0;s<24&&ok;s++)for(int t=0;t<24&&ok;t++){
            for(int k=0;k<16;k++){int i=k/4,j=k%4; int x=M[perms[s][i]][perms[t][j]], y=M[i][j];
              if(x<y){ok=0;break;} if(x>y)break;}
          }
          cnt+=ok;
        }}}
    printf("%d %ld\n",n,cnt); fflush(stdout);
  }
}
