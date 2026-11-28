// pent396.c -- structured witness search for  n(n-1)...(n-K+1) | C(2n,n)   (K = 18 is the open case)
// Family: n = (s^2-1)/24 + c,  s = 6t-1 or 6t+1 (pentagonal numbers of both kinds), c in {0,1,2}.
// For w in {1,5,7,11,13,17,19}:  n - c - (w^2-1)/24 = y1*y2/6 with y1=(s-w)/2, y2=(s+w)/2 (two factors near sqrt(n)),
// so 7 of the 18 shifts are sqrt(2n)-smooth for free; only their Kummer carry conditions remain (stage 1, a sieve on
// the integer line y).  The other 11 shifts are generic and are tested individually (stage 2).
// All code written for this project (account Salofe).  Build: gcc -O2 -march=native -o pent396 pent396.c -lm
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
typedef unsigned long long u64; typedef unsigned __int128 u128; typedef uint32_t u32;

static const int WW[7]={1,5,7,11,13,17,19};
static const int JW[7]={0,1,2,5,7,12,15};
static int K=18;                 // number of consecutive factors required
static int measure=0;            // measurement mode
static u64 P1=1024;              // primes >= P1 are stored per y (mid primes)

// ---------- 128-bit helpers ----------
static void pr128(FILE*f,u128 x){ char b[64]; int i=63; b[i]=0; if(x==0){b[--i]='0';} while(x){ b[--i]='0'+(int)(x%10); x/=10; } fputs(b+i,f); }
static inline void mul128(u128 a,u128 b,u128*hi,u128*lo){ u64 a0=(u64)a,a1=(u64)(a>>64),b0=(u64)b,b1=(u64)(b>>64);
  u128 p00=(u128)a0*b0,p01=(u128)a0*b1,p10=(u128)a1*b0,p11=(u128)a1*b1; u128 mid=(p00>>64)+(u64)p01+(u64)p10;
  *lo=(u128)(u64)p00|(mid<<64); *hi=p11+(p01>>64)+(p10>>64)+(mid>>64); }
typedef struct{ u128 n,ninv,one,r2; } mont_t;
static inline u128 montmul(u128 a,u128 b,const mont_t*M){ u128 hi,lo,mh,ml; mul128(a,b,&hi,&lo); u128 m=lo*M->ninv; mul128(m,M->n,&mh,&ml);
  u128 t=hi+mh+(lo!=0); if(t>=M->n) t-=M->n; return t; }
static void mont_init(mont_t*M,u128 n){ M->n=n; u128 x=n; for(int i=0;i<7;i++) x*=2-n*x; M->ninv=-x; M->one=(-n)%n; u128 r=M->one; for(int i=0;i<128;i++){ r<<=1; if(r>=n) r-=n; } M->r2=r; }
static int is_prime128(u128 n){ if(n<2) return 0; static const int sp[]={2,3,5,7,11,13,17,19,23,29,31,37};
  for(int i=0;i<12;i++){ if(n%sp[i]==0) return n==(u128)sp[i]; }
  mont_t M; mont_init(&M,n); u128 d=n-1; int s=0; while(!(d&1)){ d>>=1; s++; } u128 mone=n-M.one;
  for(int i=0;i<7;i++){ u128 a=montmul((u128)sp[i],M.r2,&M); u128 x=M.one; u128 e=d; u128 b=a; while(e){ if(e&1) x=montmul(x,b,&M); b=montmul(b,b,&M); e>>=1; }
    if(x==M.one||x==mone) continue; int ok=0; for(int r=1;r<s;r++){ x=montmul(x,x,&M); if(x==mone){ok=1;break;} } if(!ok) return 0; }
  return 1; }
static u128 gcd128(u128 a,u128 b){ while(b){ u128 t=a%b; a=b; b=t; } return a; }
static u64 rng_s=0x9E3779B97F4A7C15ULL; static u64 rnd64(){ rng_s^=rng_s<<13; rng_s^=rng_s>>7; rng_s^=rng_s<<17; return rng_s; }
// Brent rho; returns a nontrivial factor of composite odd n, or 0 if not found within maxit iterations
static u128 rho128(u128 n,u64 maxit){ if(!(n&1)) return 2; mont_t M; mont_init(&M,n);
  for(int tries=0;tries<50;tries++){ u128 c=(u128)(rnd64()%1000000007ULL+1); c=montmul(c,M.r2,&M); u128 y=montmul((u128)(rnd64()|1)%n,M.r2,&M),x=y,q=M.one,g=1,ys=y; u64 r=1,it=0; const u64 m=128;
    do{ x=y; for(u64 i=0;i<r;i++){ y=montmul(y,y,&M)+c; if(y>=n) y-=n; } u64 k=0;
      do{ ys=y; u64 lim=(m<r-k)?m:(r-k); for(u64 i=0;i<lim;i++){ y=montmul(y,y,&M)+c; if(y>=n) y-=n; u128 df=x>y?x-y:y-x; q=montmul(q,df,&M); } g=gcd128(q,n); k+=lim; it+=lim; if(q==0) g=n; }while(k<r&&g==1&&it<maxit);
      r<<=1; }while(g==1&&it<maxit);
    if(g==1) return 0;
    if(g==n){ g=1; int guard=0; do{ ys=montmul(ys,ys,&M)+c; if(ys>=n) ys-=n; u128 df=x>ys?x-ys:ys-x; g=gcd128(df,n); if(++guard>2000000) break; }while(g==1); }
    if(g!=1&&g!=n) return g; }
  return 0; }
// carries of p in n+n  (= v_p(C(2n,n)) by Kummer)
static int carries128(u128 p,u128 n){ u128 n2=2*n; int c=0; u128 q=p; while(q<=n2){ if(2*(n%q)>=q) c++; if(q>n2/p) break; q*=p; } return c; }
static int vp128(u128 N,u128 p){ int e=0; while(N%p==0){ N/=p; e++; } return e; }

// ---------- stage 2: generic shifts ----------
#define NSP 400
static int nsp=0; static u32 sp_p[NSP]; static double sp_inv[NSP]; static u32 sp_i24[NSP];  // primes 19 <= p < SPLIM
static const u64 SPLIM=2048;
// exact test of the prime factors (>= 19... all found) of cofactor C of shift N=n-j. returns 0 reject, 1 pass, 2 undetermined
static int resolve(u128 C,u128 N,u128 n,u64 cap){ u128 st[40]; int top=0; st[top++]=C; int und=0;
  while(top){ u128 c=st[--top]; if(c==1) continue;
    if(is_prime128(c)){ int e=vp128(N,c); if(carries128(c,n)<e) return 0; continue; }
    u128 d=rho128(c,cap); if(d==0){ und=1; continue; } st[top++]=d; st[top++]=c/d; }
  return und?2:1; }
// full exact verification: every prime in the product of the K shifts
static int verify_full(u128 n){ u128 ps[400]; int es[400]; int np=0;
  for(int i=0;i<K;i++){ u128 N=n-i; u128 st[64]; int top=0; 
    for(u64 p=2;p<200;p++){ while(N%p==0){ N/=p; int f=0; for(int a=0;a<np;a++) if(ps[a]==p){es[a]++;f=1;} if(!f){ps[np]=p;es[np]=1;np++;} } }
    st[top++]=N; while(top){ u128 c=st[--top]; if(c==1) continue; if(is_prime128(c)){ int f=0; for(int a=0;a<np;a++) if(ps[a]==c){es[a]++;f=1;} if(!f){ps[np]=c;es[np]=1;np++;} continue; }
      u128 d=rho128(c,(u64)1<<40); if(d==0) return 0; st[top++]=d; st[top++]=c/d; } }
  for(int a=0;a<np;a++) if(carries128(ps[a],n)<es[a]) return 0; return 1; }

static u64 cnt_s=0,cnt_st1=0,cnt_c=0,cnt_cheap=0,cnt_wit=0,cnt_pre=0; static u64 hist_pass[20]; static u64 gen_tested[18],gen_passed[18];
static char witname[600]; static char logname[600]; static int cmask=7; static int dump=0; static u64 pairc[3][18][18]; static u64 singc[3][18]; static u64 candc[3];
static uint16_t *sp_tab[NSP];   // sp_tab[i][x] = ((x^2-1)/24) mod p  for x = s mod p
// strong probable prime test, base 2 only (used only to reject: a prime cofactor > sqrt(2n) kills the candidate)
static int sprp2(u128 n){ mont_t M; mont_init(&M,n); u128 d=n-1; int s=0; while(!(d&1)){ d>>=1; s++; } u128 mone=n-M.one;
  u128 x=M.one; u128 two=M.one+M.one; if(two>=n) two-=n; int top=127; while(!((d>>top)&1)) top--;
  for(int i=top;i>=0;i--){ x=montmul(x,x,&M); if((d>>i)&1){ x+=x; if(x>=n) x-=n; } }
  if(x==M.one||x==mone) return 1; for(int r=1;r<s;r++){ x=montmul(x,x,&M); if(x==mone) return 1; } return 0; }
static void stage2_s(u64 s,unsigned needmask){
  // residues: for every table prime, r0 = ((s^2-1)/24) mod p ; shift j of (s,c) is divisible by p iff j == r0+c (mod p)
  uint16_t r0[NSP]; for(int i=0;i<nsp;i++){ u32 p=sp_p[i]; u64 q=(u64)((double)s*sp_inv[i]); long long x=(long long)(s-q*p); if(x<0) x+=p; else if(x>=(long long)p) x-=p; if(x<0||x>=(long long)p) x=(long long)(s%p); r0[i]=sp_tab[i][x]; }
  static const int tiny[7]={2,3,5,7,11,13,17};
  for(int c=0;c<3;c++){ if(!((needmask>>c)&1)) continue; cnt_c++;
    u128 n=((u128)s*s-1)/24+c; u128 n2=2*n; int tr[7]; for(int a=0;a<7;a++) tr[a]=(int)(n%tiny[a]);
    int issplit[18]; memset(issplit,0,sizeof issplit); for(int i=0;i<7;i++){ int j=JW[i]+c; if(j<18) issplit[j]=1; }
    u32 lst[18][16]; int ln[18]; memset(ln,0,sizeof ln);
    for(int i=0;i<nsp;i++){ u32 p=sp_p[i]; u32 r=r0[i]+c; if(r>=p) r-=p; if(r<(u32)K && !issplit[r] && ln[r]<16) lst[r][ln[r]++]=p; }
    u128 cof[18]; int pend[18]; int npend=0; int npass_exact=0; int ngen=0; int dead=0; int okv[18]; memset(okv,0,sizeof okv);
    for(int j=0;j<K&&!dead;j++){ if(issplit[j]) continue; ngen++; u128 N=n-j; u128 C=N;
      for(int a=0;a<7;a++){ if((tr[a]-j)%tiny[a]==0){ while(C%tiny[a]==0) C/=tiny[a]; } }
      for(int a=0;a<ln[j];a++){ while(C%lst[j][a]==0) C/=lst[j][a]; }
      if(measure){ int ok=1; for(int a=0;a<ln[j]&&ok;a++){ if(carries128(lst[j][a],n)<vp128(N,lst[j][a])) ok=0; }
        if(ok&&C>1) ok=(resolve(C,N,n,(u64)1<<34)==1);
        gen_tested[j]++; gen_passed[j]+=ok; npass_exact+=ok; okv[j]=ok; continue; }
      if(C==1) continue;
      if(C<(u128)SPLIM*SPLIM || sprp2(C)){ // (probable) prime cofactor
        if((u128)C*C>n2){ dead=1; break; }
        if(C<(u128)SPLIM*SPLIM || is_prime128(C)){ if(carries128(C,n)<1){ dead=1; break; } continue; } }
      cof[npend]=C; pend[npend]=j; npend++; }
    if(measure){ hist_pass[npass_exact]++; candc[c]++; for(int j=0;j<K;j++) if(okv[j]){ singc[c][j]++; for(int j2=j+1;j2<K;j2++) if(okv[j2]) pairc[c][j][j2]++; } if(npass_exact<ngen) continue; }
    if(dead) continue;
    cnt_cheap++;
    static const u64 caps[4]={1<<9,1<<13,1<<18,(u64)1<<34};
    for(int rd=0;rd<4&&npend>0&&!dead;rd++){ int m=0; for(int a=0;a<npend;a++){ int r=resolve(cof[a],n-pend[a],n,caps[rd]); if(r==0){ dead=1; break; } if(r==2){ cof[m]=cof[a]; pend[m]=pend[a]; m++; } } npend=m; }
    if(dead) continue;
    if(npend>0){ fprintf(stderr,"UNRESOLVED s=%llu c=%d\n",s,c); }
    cnt_pre++;
    if(verify_full(n)){ cnt_wit++; printf("WITNESS K=%d s=%llu c=%d n=",K,s,c); pr128(stdout,n); printf("\n"); fflush(stdout);
      fprintf(stderr,"WITNESS K=%d s=%llu c=%d n=",K,s,c); pr128(stderr,n); fprintf(stderr,"\n");
      const char*files[3]; files[0]=witname; files[1]=getenv("WITFILE"); files[2]=getenv("WITFILE2");
      for(int a=0;a<3;a++) if(files[a]&&files[a][0]){ FILE*f=fopen(files[a],"a"); if(f){ fprintf(f,"WITNESS K=%d s=%llu c=%d n=",K,s,c); pr128(f,n); fprintf(f,"\n"); fclose(f); } } }
  }
}

// ---------- stage 2, shared version: the three candidates c = 0,1,2 of one s use the same 20 integers n0 - i ----------
static const int ISJ[20]={0,0, 1,1,1,0,0,1,0,1,0,0,0,0,1,0,0,1,0,0};   // index i+2 ; i in {0,1,2,5,7,12,15} are the split shifts
static int resolve_shared(u128 C,u128 M,u128 n0,int i,unsigned*alive,const int*lo,const int*hi,u64 cap){ u128 st[40]; int top=0; st[top++]=C; int und=0;
  while(top){ u128 c=st[--top]; if(c==1) continue;
    if(is_prime128(c)){ int e=vp128(M,c); int users=0; for(int cc=0;cc<3;cc++) if(((*alive)>>cc&1)&&i>=lo[cc]&&i<=hi[cc]){ if(carries128(c,n0+cc)<e) *alive&=~(1u<<cc); else users++; }
      if(!users) return 1; continue; }
    u128 d=rho128(c,cap); if(d==0){ und=1; continue; } st[top++]=d; st[top++]=c/d; }
  return und?2:1; }
static void stage2_shared(u64 s,unsigned needmask){
  u128 n0=((u128)s*s-1)/24; u128 n2max=2*(n0+2);
  int lo[3],hi[3]; for(int c=0;c<3;c++){ lo[c]=-c; hi[c]=K-1-c; }
  unsigned alive=needmask&7; for(int c=0;c<3;c++) if(alive>>c&1) cnt_c++;
  u32 lst[20][16]; int ln[20]; memset(ln,0,sizeof ln);
  for(int k=0;k<nsp;k++){ u32 p=sp_p[k]; u64 q=(u64)((double)s*sp_inv[k]); long long x=(long long)(s-q*p); if(x<0) x+=p; else if(x>=(long long)p) x-=p; if(x<0||x>=(long long)p) x=(long long)(s%p);
    u32 r=sp_tab[k][x]; int i; if(r<=17) i=(int)r; else if(r+2>=p) i=(int)r-(int)p; else continue; if(ISJ[i+2]) continue; if(ln[i+2]<16) lst[i+2][ln[i+2]++]=p; }
  static const int tiny[7]={2,3,5,7,11,13,17}; int tr[7]; for(int a=0;a<7;a++) tr[a]=(int)(n0%tiny[a]);
  u128 C[20]; int st[20]; memset(st,0,sizeof st);
  // integers used by 3, then 2, then 1 of the candidates
  for(int want=3;want>=1;want--) for(int i=-2;i<=17;i++){ if(ISJ[i+2]||st[i+2]) continue; int users=0,cnt=0; for(int c=0;c<3;c++) if(i>=lo[c]&&i<=hi[c]){ cnt+=(needmask>>c&1); users+=(alive>>c&1); }
      if(cnt!=want||!users) continue;
      u128 M=(u128)((__int128)n0-i); u128 c0=M; for(int a=0;a<7;a++) if((tr[a]-i)%tiny[a]==0){ while(c0%tiny[a]==0) c0/=tiny[a]; }
      for(int a=0;a<ln[i+2];a++){ while(c0%lst[i+2][a]==0) c0/=lst[i+2][a]; }
      C[i+2]=c0;
      if(c0==1){ st[i+2]=1; continue; }
      if(c0<(u128)SPLIM*SPLIM||sprp2(c0)){
        if(c0*c0>n2max){ st[i+2]=4; for(int c=0;c<3;c++) if(i>=lo[c]&&i<=hi[c]) alive&=~(1u<<c); if(!alive) return; continue; }
        if(c0<(u128)SPLIM*SPLIM||is_prime128(c0)){ st[i+2]=2; for(int c=0;c<3;c++) if((alive>>c&1)&&i>=lo[c]&&i<=hi[c]&&carries128(c0,n0+c)<1) alive&=~(1u<<c); if(!alive) return; continue; } }
      st[i+2]=3; }
  if(!alive) return;
  for(int c=0;c<3;c++) if(alive>>c&1) cnt_cheap++;
  static const u64 caps[4]={1<<9,1<<13,1<<18,(u64)1<<34};
  for(int rd=0;rd<4&&alive;rd++){ int left=0; for(int i=-2;i<=17&&alive;i++){ if(st[i+2]!=3) continue; int users=0; for(int c=0;c<3;c++) if((alive>>c&1)&&i>=lo[c]&&i<=hi[c]) users++; if(!users) continue;
      int r=resolve_shared(C[i+2],(u128)((__int128)n0-i),n0,i,&alive,lo,hi,caps[rd]); if(r==1) st[i+2]=1; else left++; }
    if(!left) break; }
  for(int c=0;c<3;c++){ if(!(alive>>c&1)) continue; u128 n=n0+c; cnt_pre++;
    if(verify_full(n)){ cnt_wit++; printf("WITNESS K=%d s=%llu c=%d n=",K,s,c); pr128(stdout,n); printf("\n"); fflush(stdout);
      fprintf(stderr,"WITNESS K=%d s=%llu c=%d n=",K,s,c); pr128(stderr,n); fprintf(stderr,"\n");
      const char*files[3]; files[0]=witname; files[1]=getenv("WITFILE"); files[2]=getenv("WITFILE2");
      for(int a=0;a<3;a++) if(files[a]&&files[a][0]){ FILE*f=fopen(files[a],"a"); if(f){ fprintf(f,"WITNESS K=%d s=%llu c=%d n=",K,s,c); pr128(f,n); fprintf(f,"\n"); fclose(f); } } } }
}

// ---------- stage 1: forms on the y line ----------
typedef struct{ u64 q,inv,lim,next,nextsq; double dinv6p; u32 p; u32 pad; } item_t;
static item_t *items; static u64 ni=0;
static u64 *Rarr,*Sarr; static u32 (*mp)[4]; static unsigned char *mcnt; static u64 Y0;
static u64 c3lo,c3hi,c4lo,c4hi;   // integer cube / fourth roots of 2n at both ends of the current segment
static u64 icbrt128(u128 v){ u64 x=(u64)cbrtl((long double)v); while((u128)x*x*x>v) x--; while((u128)(x+1)*(x+1)*(x+1)<=v) x++; return x; }
static u64 iroot4_128(u128 v){ u64 x=(u64)sqrtl(sqrtl((long double)v)); while((u128)x*x*x*x>v) x--; while((u128)(x+1)*(x+1)*(x+1)*(x+1)<=v) x++; return x; }
static inline int le3(u64 p,u128 n2){ if(p<=c3lo) return 1; if(p>c3hi) return 0; return (u128)p*p<=n2/p; }
static inline int le4(u64 p,u128 n2){ if(p<=c4lo) return 1; if(p>c4hi) return 0; return (u128)p*p<=n2/((u128)p*p); }
static inline u64 mulmod_ld(u64 a,u64 b,u64 m){ u64 q=(u64)((long double)a*(long double)b/(long double)m); long long r=(long long)(a*b-q*m); if(r<0) r+=m; else if((u64)r>=m) r-=m; return (u64)r; }
// exact count of carries for prime p | y (p^e || y) of the shift N = y*yp/6
static int slow_count(u64 p,int e,u64 y,u64 yp,u128 n2){ u128 m=((u128)y*yp/6)/p; int cnt=0; u128 q=p; while(q<=n2/p){ u128 r=m%q; if(2*r>q) cnt++; q*=p; } return cnt>=e; }
// p | y exactly once, sig = y/p, partner yp = y +- w.  returns 1 iff p gets a carry (exact).
static inline int check_e1(u64 p,u64 sig,u64 y,u64 yp,int sgnplus,int w,u128 n2){
  u64 a=sig%6; a=(a*a)%6; u64 sixp=6*p; u64 b=sig*(u64)w;
  if(b>=sixp){ u64 q=(u64)((double)b/(double)sixp); long long r=(long long)(b-q*sixp); if(r<0) r+=sixp; else if((u64)r>=sixp) r-=sixp; b=(u64)r; }
  u64 X6=a*p+(sgnplus?b:sixp-b); if(X6>=sixp) X6-=sixp;
  if(X6>3*p) return 1;
  if(!le3(p,n2)) return 0;
  if(p<(1u<<29)){ u64 q2=p*p; u64 m6=6*q2; u64 X=mulmod_ld(sig<m6?sig:sig%m6,yp<m6?yp:yp%m6,m6); if(X>3*q2) return 1;
    if(!le4(p,n2)) return 0;
    if(p<900000){ u64 q3=q2*p; m6=6*q3; X=mulmod_ld(sig<m6?sig:sig%m6,yp<m6?yp:yp%m6,m6); if(X>3*q3) return 1; } }
  return slow_count(p,1,y,yp,n2); }
// forms order per class of s mod 12: hostile forms first
static int ord_w[12][14], ord_sg[12][14];
static void build_orders(void){ for(int cls=1;cls<12;cls+=2){ if(cls%3==0) continue; int n=0; 
    for(int pass=0;pass<2;pass++) for(int i=6;i>=0;i--){ int w=WW[i]; int rho=(cls*w)%12;
      for(int sg=1;sg>=0;sg--){ int friendly = (rho==7) || (rho==11&&sg==0) || (rho==5&&sg==1);
        if((pass==0&&!friendly)||(pass==1&&friendly)){ ord_w[cls][n]=i; ord_sg[cls][n]=sg; n++; } } } } }
// after the sieve: turn (Rarr,Sarr) into (cofactor prime or 1, y / cofactor)
static void finish_segment(u64 len){ for(u64 i=19;i<19+len;i++){ u64 R=Rarr[i],f=Sarr[i]; int tz=__builtin_ctzll(R); R>>=tz; f<<=tz; while(R%3==0){ R/=3; f*=3; }
    if(mcnt[i]&0x80){ int kk=mcnt[i]&7; for(int t=0;t<kk;t++){ u64 p=items[mp[i][t]].p; while(R%p==0){ R/=p; f*=p; } } }
    Rarr[i]=R; Sarr[i]=f; } }
static inline int eval_s(u64 s,u128 n2,unsigned wmask){ int cls=(int)(s%12);
  for(int k=0;k<14;k++){ int wi=ord_w[cls][k]; if(!((wmask>>wi)&1)) continue; int w=WW[wi]; int sg=ord_sg[cls][k];
    u64 y=sg?(s-w)/2:(s+w)/2; u64 i=y-Y0; u64 R=Rarr[i];
    if(R>1){ u64 yp=sg?y+w:y-w; if(!check_e1(R,Sarr[i],y,yp,sg,w,n2)) return 0; } }
  for(int k=0;k<14;k++){ int wi=ord_w[cls][k]; if(!((wmask>>wi)&1)) continue; int w=WW[wi]; int sg=ord_sg[cls][k];
    u64 y=sg?(s-w)/2:(s+w)/2, yp=sg?y+w:y-w; u64 i=y-Y0; int kk=mcnt[i]&7;
    for(int t=kk-1;t>=0;t--){ item_t*it=&items[mp[i][t]]; u64 p=it->p; u64 sig=y*it->inv; 
      if(sig*it->inv<=it->lim){ int e=1; u64 z=sig; while(z*it->inv<=it->lim){ z*=it->inv; e++; } if(!slow_count(p,e,y,yp,n2)) return 0; }
      else if(!check_e1(p,sig,y,yp,sg,w,n2)) return 0; } }
  return 1; }

typedef struct{ u32*a; u32 n,cap; } bucket_t;
static inline void bk_push(bucket_t*b,u32 id){ if(b->n==b->cap){ b->cap=b->cap?2*b->cap:64; b->a=realloc(b->a,(size_t)b->cap*4); } b->a[b->n++]=id; }
int main(int argc,char**argv){
  if(argc<4){ fprintf(stderr,"usage: %s y_start y_end outprefix [K=18] [measure=0] [cmask=7] [log2L=16]\n",argv[0]); return 1; }
  u64 ys=strtoull(argv[1],0,10), ye=strtoull(argv[2],0,10); const char*pre=argv[3]; if(argc>4) K=atoi(argv[4]); if(argc>5) measure=atoi(argv[5]); if(argc>6) cmask=atoi(argv[6]);
  int lgL=16; if(argc>7) lgL=atoi(argv[7]); if(getenv("DUMP")) dump=1;
  char fn[512]; snprintf(witname,sizeof witname,"%s.wit",pre); snprintf(logname,sizeof logname,"%s.log",pre); snprintf(fn,sizeof fn,"%s.ckpt",pre);
  int resumed=0; u64 ys_arg=ys;
  { FILE*f=fopen(fn,"r"); if(f){ u64 y; if(fscanf(f,"%llu",&y)==1 && y>ys && y<=ye){ ys=y; resumed=1; fprintf(stderr,"resuming at y=%llu\n",ys); } fclose(f); } }
  // a fresh range starts 19 below y_start so that consecutive ranges leave no gap in s (first s scanned is 2*y_start-19)
  if(!resumed && ys>=19) ys-=19;
  build_orders();
  u64 B=(u64)sqrt((double)ye+64)+2; if(B<SPLIM) B=SPLIM; char*isc=calloc(B+1,1); u64 np=0; for(u64 i=2;i<=B;i++){ if(!isc[i]){ np++; for(u64 j=i*i;j<=B;j+=i) isc[j]=1; } }
  u64 cap=np+4000; items=malloc(cap*sizeof(item_t));
  for(u64 p=5;p<=B;p++){ if(isc[p]) continue; u64 inv=p; for(int k=0;k<6;k++) inv*=2-p*inv;
    if(p>=19&&p<SPLIM&&nsp<NSP){ sp_p[nsp]=(u32)p; sp_inv[nsp]=1.0/(double)p; u64 i24=1; while((i24*24)%p!=1) i24++; sp_i24[nsp]=(u32)i24;
      sp_tab[nsp]=malloc(p*sizeof(uint16_t)); for(u64 x=0;x<p;x++) sp_tab[nsp][x]=(uint16_t)(((x*x+p-1)%p*i24)%p); nsp++; }
    u64 q=p; while(1){ item_t*it=&items[ni++]; it->q=q; it->inv=inv; it->lim=(~(u64)0)/p; it->p=(u32)p; it->dinv6p=1.0/(6.0*(double)p); it->nextsq=~(u64)0; if(p>=P1) break; if(q>(ye+64)/p) break; q*=p; if(ni+2>=cap) break; } }
  free(isc);
  const u64 L=(u64)1<<lgL; const u64 AL=L+19; Rarr=malloc(AL*8); Sarr=malloc(AL*8); mp=malloc(AL*sizeof(*mp)); mcnt=malloc(AL);
  unsigned need[3]; for(int c=0;c<3;c++){ need[c]=0; for(int i=0;i<7;i++) if(JW[i]+c<K) need[c]|=1u<<i; }
  // three classes of sieve items by stride q: dense (q<=L), bucketed (L<q<=QR), sparse (q>QR)
  const u64 QR=2*B+2*L; u64 NB=1; while(NB<QR/L+4) NB<<=1; bucket_t*bk=calloc(NB,sizeof(bucket_t));
  u32*dense=malloc(ni*4),*sparse=malloc(ni*4); u64 nd=0,nsps=0;
  for(u64 i=0;i<ni;i++){ u64 q=items[i].q; u64 r=ys%q; items[i].next=r?ys+q-r:ys; if(items[i].p>=P1){ u64 p2=q*q; u64 r2=ys%p2; items[i].nextsq=r2?ys+p2-r2:ys; }
    if(q<=L) dense[nd++]=(u32)i; else if(q<=QR){ u64 g=(items[i].next-ys)/L; bk_push(&bk[g&(NB-1)],(u32)i); } else sparse[nsps++]=(u32)i; }
  time_t t0=time(0),tl=t0; u64 ystart=ys;
  for(u64 g=0;;g++){ u64 y0=ys+g*L; if(y0+40>=ye&&g>0) break; if(y0>=ye) break; u64 len=L; if(y0+len>ye) len=ye-y0; u64 yend=y0+len;
    if(g>0){ memmove(Rarr,Rarr+L,19*8); memmove(Sarr,Sarr+L,19*8); memmove(mp,mp+L,19*sizeof(*mp)); memmove(mcnt,mcnt+L,19); }
    Y0=y0-19;   // index of y is y-Y0 ; the new region is [19, 19+len)
    for(u64 i=0;i<len;i++){ Rarr[19+i]=y0+i; Sarr[19+i]=1; } memset(mcnt+19,0,len);
    for(u64 a=0;a<nd;a++){ item_t*it=&items[dense[a]]; u64 nx=it->next; if(nx>=yend) continue; u64 q=it->q,inv=it->inv; u32 p=it->p;
      if(q==p&&p>=P1){ u64 nsq=it->nextsq; for(;nx<yend;nx+=q){ u64 k=nx-Y0; Rarr[k]*=inv; Sarr[k]*=p; if((mcnt[k]&7)<4){ mp[k][mcnt[k]&7]=dense[a]; mcnt[k]++; } if(nx==nsq){ mcnt[k]|=0x80; nsq+=q*q; } } it->nextsq=nsq; }
      else { for(;nx<yend;nx+=q){ u64 k=nx-Y0; Rarr[k]*=inv; Sarr[k]*=p; } }
      it->next=nx; }
    for(u64 a=0;a<nsps;a++){ item_t*it=&items[sparse[a]]; u64 nx=it->next; if(nx>=yend) continue; u64 q=it->q,inv=it->inv; u32 p=it->p;
      for(;nx<yend;nx+=q){ u64 k=nx-Y0; Rarr[k]*=inv; Sarr[k]*=p; if(q==p&&p>=P1){ if((mcnt[k]&7)<4){ mp[k][mcnt[k]&7]=sparse[a]; mcnt[k]++; } if(nx==it->nextsq){ mcnt[k]|=0x80; it->nextsq+=q*q; } } }
      it->next=nx; }
    { bucket_t*b=&bk[g&(NB-1)]; for(u32 a=0;a<b->n;a++){ u32 id=b->a[a]; item_t*it=&items[id]; u64 nx=it->next; if(nx>=yend) continue; u64 q=it->q; u32 p=it->p; u64 k=nx-Y0;
        Rarr[k]*=it->inv; Sarr[k]*=p; if(q==p&&p>=P1){ if((mcnt[k]&7)<4){ mp[k][mcnt[k]&7]=id; mcnt[k]++; } if(nx==it->nextsq){ mcnt[k]|=0x80; it->nextsq+=q*q; } }
        nx+=q; it->next=nx; u64 g2=(nx-ys)/L; bk_push(&bk[g2&(NB-1)],id); }
      b->n=0; }
    finish_segment(len);
    u64 s_lo=(g==0)?2*y0+19:2*y0-19, s_hi=2*(yend-1)-19;
    { u128 a2=((u128)s_lo*s_lo-1)/12, b2=((u128)s_hi*s_hi-1)/12; c3lo=icbrt128(a2); c3hi=icbrt128(b2); c4lo=iroot4_128(a2); c4hi=iroot4_128(b2); }
    for(u64 s=s_lo;s<=s_hi;s+=2){ if(s%3==0) continue; cnt_s++;
      u128 n2=((u128)s*s-1)/12;
      if(K==18){ if(!eval_s(s,n2,127)) continue; cnt_st1++; if(dump) printf("S1 %llu\n",s); if(measure) stage2_s(s,cmask); else stage2_shared(s,cmask); }
      else { unsigned nm=0; for(int c=0;c<3;c++) if((cmask>>c&1)&&eval_s(s,n2,need[c])) nm|=1u<<c; if(nm){ cnt_st1++; if(measure) stage2_s(s,nm); else stage2_shared(s,nm); } }
    }
    if(yend>=ye) break;
    if((g&63)==63){ time_t now=time(0); if(now-tl>=60){ tl=now; FILE*f=fopen(fn,"w"); if(f){ fprintf(f,"%llu\n",yend-19); fclose(f); }
        FILE*lf=fopen(logname,"a"); if(lf){ fprintf(lf,"[%lds] from=%llu y=%llu s_valid=%llu st1=%llu (%.3e) cand=%llu cheap_surv=%llu wit=%llu rate=%.3e y/sec\n",(long)(now-t0),ystart,yend-19,cnt_s,cnt_st1,(double)cnt_st1/cnt_s,cnt_c,cnt_cheap,cnt_wit,(double)(yend-ystart)/(now-t0+1e-9)); fclose(lf); } } }
  }
  { FILE*f=fopen(fn,"w"); if(f){ fprintf(f,"%llu\n",ye); fclose(f); } }
  time_t now=time(0);
  printf("DONE y=[%llu,%llu) K=%d s_valid=%llu st1=%llu (%.4e) cand=%llu cheap_surv=%llu before_final_check=%llu wit=%llu secs=%ld\n",ys,ye,K,cnt_s,cnt_st1,(double)cnt_st1/(cnt_s?cnt_s:1),cnt_c,cnt_cheap,cnt_pre,cnt_wit,(long)(now-t0));
  if(!measure&&!dump){ FILE*lf=fopen(logname,"a"); if(lf){ fprintf(lf,"DONE y=[%llu,%llu) K=%d s_valid=%llu st1=%llu cand=%llu cheap_surv=%llu wit=%llu secs=%ld\n",ys,ye,K,cnt_s,cnt_st1,cnt_c,cnt_cheap,cnt_wit,(long)(now-t0)); fclose(lf); } }
  if(measure){ printf("generic shift exact pass rates (among stage-1 survivors):\n"); for(int j=0;j<18;j++) if(gen_tested[j]){ double r=(double)gen_passed[j]/gen_tested[j]; printf("  j=%2d tested=%llu rate=%.4f\n",j,gen_tested[j],r); }
    printf("histogram of number of generic shifts passing:"); for(int i=0;i<12;i++) printf(" %llu",hist_pass[i]); printf("\n");
    double num[18],den[18]; for(int d=0;d<18;d++){num[d]=0;den[d]=0;} double tn=0,td=0;
    for(int c=0;c<3;c++) if(candc[c]) for(int j=0;j<18;j++) for(int j2=j+1;j2<18;j2++) if(singc[c][j]&&singc[c][j2]){ double ex=(double)singc[c][j]*singc[c][j2]/candc[c]; num[j2-j]+=pairc[c][j][j2]; den[j2-j]+=ex; tn+=pairc[c][j][j2]; td+=ex; }
    printf("pair ratio observed/independent by distance:"); for(int d=1;d<18;d++) if(den[d]>0) printf(" d%d:%.3f(%.0f)",d,num[d]/den[d],num[d]); printf("\n overall pair ratio %.4f (pairs observed %.0f)\n",tn/td,tn); }
  (void)ys_arg; return 0; }
