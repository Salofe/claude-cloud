import numpy as np, math
D='/home/user/claude-cloud/lefttosolve/moonshots/prize-run2-2026-11-28/erdos50/'
cdf=np.load(D+'cdf_W100000.npy'); delta=1e-6
W=100000
sv=np.ones(W+1,bool); sv[:2]=False
for i in range(2,int(W**.5)+1):
    if sv[i]: sv[i*i::i]=False
P=np.nonzero(sv)[0]; lam=-np.log(1-1/P); logphi=np.log(P-1.0)
def Fg(y): return cdf[np.clip((np.asarray(y)/delta).astype(np.int64),0,len(cdf)-1)]
rng=np.random.default_rng(5)
eg=math.exp(-0.5772156649)
ks=list(range(5,14))
for s in (2.0,3.0):
    n=20000
    a=np.minimum(1.0,s/P)
    Z=np.zeros(n); LP={k:np.zeros(n) for k in ks}
    for i in range(0,len(P),1000):
        blk=(rng.random((n,len(P[i:i+1000])))<a[i:i+1000])
        Z+=blk@lam[i:i+1000]
        for k in ks:
            msk=(P[i:i+1000]<=2**k)
            if msk.any(): LP[k]+=blk[:,msk]@logphi[i:i+1000][msk]
    ok=(Z>0.05)&(Z<2.8)
    light=ok.copy()
    for k in ks:
        own=eg/(k*math.log(2))/np.exp(LP[k])/2.0**-k
        light&=(own<0.02)
    Zs=Z[light]
    R=np.array([(Fg(Zs+2.0**-k)-Fg(Zs))/2.0**-k for k in ks]); L=np.array([(Fg(Zs)-Fg(Zs-2.0**-k))/2.0**-k for k in ks])
    R=np.maximum(R,1e-9); L=np.maximum(L,1e-9)
    lr=np.log(R); ll=np.log(L)
    print('s=',s,'points light at all scales:',light.sum(),'of',ok.sum())
    print('  median R by k:',np.round(np.median(R,axis=1),3))
    print('  median L by k:',np.round(np.median(L,axis=1),3))
    print('  std of log R level at k=9:',round(float(lr[4].std()),3),' std of log L:',round(float(ll[4].std()),3))
    for (i,j) in ((0,2),(2,4),(4,6),(6,8),(4,8),(0,8)):
        print('  k',ks[i],'->',ks[j],': std incr logR',round(float((lr[j]-lr[i]).std()),3),' median |incr|',round(float(np.median(np.abs(lr[j]-lr[i]))),3),
              '| logL std',round(float((ll[j]-ll[i]).std()),3),' med',round(float(np.median(np.abs(ll[j]-ll[i]))),3),
              '| corr(logR_i,logR_j)',round(float(np.corrcoef(lr[i],lr[j])[0,1]),3))
    print('  median |log R - log L| by k:',np.round(np.median(np.abs(lr-ll),axis=1),3))
    # per-point spread across all 9 scales, both sides
    A=np.vstack([lr,ll]); spread=A.max(axis=0)-A.min(axis=0)
    print('  spread over 18 values: quantiles 1%,10%,50%:',np.round(np.quantile(spread,[.01,.1,.5]),3))
# compare: Lebesgue-random points
ys=rng.uniform(0.4,1.6,20000)
R=np.maximum(np.array([(Fg(ys+2.0**-k)-Fg(ys))/2.0**-k for k in ks]),1e-9); L=np.maximum(np.array([(Fg(ys)-Fg(ys-2.0**-k))/2.0**-k for k in ks]),1e-9)
A=np.vstack([np.log(R),np.log(L)]); spread=A.max(axis=0)-A.min(axis=0)
print('Lebesgue points: spread quantiles 1%,10%,50%:',np.round(np.quantile(spread,[.01,.1,.5]),3), ' median |logR-logL| by k',np.round(np.median(np.abs(np.log(R)-np.log(L)),axis=1),3))
