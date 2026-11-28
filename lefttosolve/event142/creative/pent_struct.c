// pent_struct.c -- pass rate of the 7 structured shifts of n=(m^2-1)/24 by residue class of m.
// usage: pent_struct M0 COUNT MOD
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static int *spf; 
static int carries(u128 n,u64 p){ int c=0,cnt=0; while(n){ u64 d=(u64)(n%p); if(2*d+c>=p){c=1;cnt++;} else c=0; n/=p; } return cnt; }
int main(int argc,char**argv){ u64 M0=strtoull(argv[1],0,10), CNT=strtoull(argv[2],0,10), MOD=strtoull(argv[3],0,10);
  u64 lo=M0-32, len=3*CNT+200; // sieve smallest prime factor on [lo, lo+len)
  u64 hi=lo+len; u64 r=1; while(r*r<hi) r++;
  u64 *rem=malloc(len*sizeof(u64)); unsigned *fac=malloc(len*10*sizeof(unsigned)); unsigned char *nf=calloc(len,1);
  for(u64 j=0;j<len;j++) rem[j]=lo+j;
  char *sv=calloc(r+2,1);
  for(u64 p=2;p<=r;p++){ if(sv[p]) continue; for(u64 q=p*p;q<=r;q+=p) sv[q]=1;
    for(u64 j=((lo+p-1)/p)*p-lo;j<len;j+=p){ while(rem[j]%p==0){ rem[j]/=p; if(p>=19 && nf[j]<10) fac[j*10+nf[j]++]=(unsigned)p; } } }
  static const int S[7]={1,5,7,11,13,17,19}; static const int I[7]={0,1,2,5,7,12,15};
  long *tot=calloc(MOD,sizeof(long)), *ok=calloc(MOD,sizeof(long)); long T=0,OK=0; long okshift[7]={0};
  for(u64 m=M0|1; T<(long)CNT; m+=2){ if(m%3==0) continue; T++; tot[m%MOD]++;
    u128 n=((u128)m*m-1)/24; int all=1;
    for(int t=0;t<7;t++){ int good=1;
      for(int sg=0;sg<2&&good;sg++){ u64 j=sg? m+S[t]: m-S[t]; u64 idx=j-lo;
        // primes >= 19 of j, with multiplicity (same prime may appear repeated in fac list)
        for(int a=0;a<nf[idx]&&good;a++){ u64 p=fac[idx*10+a]; int e=1; while(a+1<nf[idx]&&fac[idx*10+a+1]==p){a++;e++;}
          // p may also divide the other form only if p | 2s, i.e. p = s (s prime >= 19: only 19)
          u64 other= sg? m-S[t]: m+S[t]; while(other%p==0){ other/=p; e++; } if(sg==1 && (m-S[t])%p==0) { continue; }
          if(carries(n,p)<e) good=0; }
        if(good && rem[idx]>1){ if(carries(n,rem[idx])<1) good=0; } }
      okshift[t]+=good; if(!good) all=0; }
    if(all){ OK++; ok[m%MOD]++; } }
  printf("samples %ld all7 %ld rate %.6f; per-shift:",T,OK,(double)OK/T); for(int t=0;t<7;t++) printf(" %.3f",(double)okshift[t]/T); printf("\n");
  // print best classes
  for(int rep=0;rep<12;rep++){ double best=-1; u64 bi=0; for(u64 c=0;c<MOD;c++) if(tot[c]>0){ double v=(double)ok[c]/tot[c]; if(v>best){best=v;bi=c;} }
    printf("class %llu mod %llu: rate %.6f (%ld/%ld)\n",bi,MOD,best,ok[bi],tot[bi]); tot[bi]=0; }
  long zero=0,cls=0; for(u64 c=0;c<MOD;c++) if(c%2&&c%3){cls++; if(ok[c]==0) zero++;} printf("classes coprime to 6: %ld, with zero passes: %ld\n",cls,zero);
  return 0; }
