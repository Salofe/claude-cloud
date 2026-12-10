#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
int S; uint64_t row[64]; int used[70]; int maxk;
long long nodes=0, found=0; long long maxfound;
uint64_t seenmask[200000][2]; int nseen=0;
int px[70],py[70],pw[70],ph[70]; int stackk[70]; int depth=0;
static void record(){
  uint64_t m0=0,m1=0;
  for(int k=1;k<=maxk;k++) if(used[k]){ if(k<64) m0|=1ULL<<k; else m1|=1ULL<<(k-64);}
  for(int i=0;i<nseen;i++) if(seenmask[i][0]==m0&&seenmask[i][1]==m1) return;
  if(nseen<200000){seenmask[nseen][0]=m0;seenmask[nseen][1]=m1;nseen++;}
  printf("S %d :",S); for(int k=1;k<=maxk;k++) if(used[k]) printf(" %d",k);
  printf(" | ");
  for(int i=0;i<depth;i++){int k=stackk[i]; printf("%d@%d,%d,%dx%d ",k,px[k],py[k],pw[k],ph[k]);}
  printf("\n"); fflush(stdout); found++;
}
static void dfs(){
  nodes++;
  int r=-1,c=-1; uint64_t full=(S==64)?~0ULL:((1ULL<<S)-1);
  for(int i=0;i<S;i++) if(row[i]!=full){ r=i; uint64_t inv=~row[i]&full; c=__builtin_ctzll(inv); break; }
  if(r<0){ record(); return; }
  if(found>=maxfound) return;
  // run length of empty cells from c in row r
  uint64_t inv=~row[r]&full; int run=0; while(c+run<S && (inv>>(c+run)&1)) run++;
  for(int k=1;k<=maxk;k++){ if(used[k]) continue;
    for(int o=0;o<2;o++){ int w=o?k:k+1, h=o?k+1:k;
      if(w>run || r+h>S) continue;
      uint64_t m=((w==64)?~0ULL:((1ULL<<w)-1))<<c; int ok=1;
      for(int i=r;i<r+h;i++) if(row[i]&m){ok=0;break;}
      if(!ok) continue;
      for(int i=r;i<r+h;i++) row[i]|=m; used[k]=1; px[k]=c;py[k]=r;pw[k]=w;ph[k]=h; stackk[depth++]=k;
      dfs();
      depth--; used[k]=0; for(int i=r;i<r+h;i++) row[i]&=~m;
      if(found>=maxfound) return;
    }
  }
}
int main(int argc,char**argv){ S=atoi(argv[1]); maxk=argc>2?atoi(argv[2]):S-1; maxfound=argc>3?atoll(argv[3]):1000000;
  if(maxk>S-1) maxk=S-1;
  memset(row,0,sizeof row); dfs(); fprintf(stderr,"S=%d nodes=%lld sets=%d\n",S,nodes,nseen); }
