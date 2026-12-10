#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
int S; u128 row[130]; int avail[130]; int pool[130]; int np=0;
long long nodes=0, limit=2000000000LL; int done=0;
int px[130],py[130],pw[130],ph[130];
static int ctz128(u128 x){ unsigned long long lo=(unsigned long long)x; if(lo) return __builtin_ctzll(lo); return 64+__builtin_ctzll((unsigned long long)(x>>64)); }
static int minw(){ int m=1000; for(int i=0;i<np;i++){int k=pool[i]; if(avail[k]&&k<m) m=k;} return m; }
static void dfs(){
  if(done) return; nodes++; if(nodes>limit){done=2;return;}
  u128 full=(S==128)?~(u128)0:(((u128)1<<S)-1);
  int r=-1,c=-1;
  for(int i=0;i<S;i++) if(row[i]!=full){ r=i; c=ctz128(~row[i]&full); break; }
  if(r<0){ done=1; printf("TILED S=%d:",S); for(int i=0;i<np;i++){int k=pool[i]; printf(" %d@%d,%d,%dx%d",k,px[k],py[k],pw[k],ph[k]);} printf("\n"); return; }
  u128 inv=~row[r]&full; int run=0; while(c+run<S && ((inv>>(c+run))&1)) run++;
  int mw=minw();
  for(int i=np-1;i>=0;i--){ int k=pool[i]; if(!avail[k]) continue;
    for(int o=0;o<2;o++){ int w=o?k:k+1, h=o?k+1:k;
      if(w>run || r+h>S) continue;
      int g=run-w; if(g>0 && g<mw && !(g==mw)) { /* leftover gap smaller than any remaining width (approx: ignores current piece) */ if(g<mw) continue; }
      u128 m=((w==128)?~(u128)0:(((u128)1<<w)-1))<<c; int ok=1;
      for(int j=r;j<r+h;j++) if(row[j]&m){ok=0;break;}
      if(!ok) continue;
      for(int j=r;j<r+h;j++) row[j]|=m; avail[k]=0; px[k]=c;py[k]=r;pw[k]=w;ph[k]=h;
      dfs();
      avail[k]=1; for(int j=r;j<r+h;j++) row[j]&=~m;
      if(done) return;
    }
  }
}
int main(int argc,char**argv){ S=atoi(argv[1]); if(getenv("LIMIT")) limit=atoll(getenv("LIMIT"));
  for(int i=2;i<argc;i++){ pool[np++]=atoi(argv[i]); avail[atoi(argv[i])]=1; }
  memset(row,0,sizeof row); dfs(); fprintf(stderr,"S=%d nodes=%lld result=%s\n",S,nodes,done==1?"TILED":done==2?"LIMIT":"NONE"); }
