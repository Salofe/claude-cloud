import numpy as np, math
D='/home/user/claude-cloud/lefttosolve/moonshots/prize-run2-2026-11-28/erdos50/'
cdf=np.load(D+'cdf_W100000.npy'); delta=1e-6
W=100000
sv=np.ones(W+1,bool); sv[:2]=False
for i in range(2,int(W**.5)+1):
    if sv[i]: sv[i*i::i]=False
P=np.nonzero(sv)[0]; lam=-np.log(1-1/P); logphi=np.log(P-1.0)
def Fg(y): return cdf[np.clip((np.asarray(y)/delta).astype(np.int64),0,len(cdf)-1)]
rng=np.random.default_rng(11)
eg=math.exp(-0.5772156649)
ks=[5,7,9,11,13]
print('tilt scan: quantiles (25,50,75) of symmetric density; all points / points with light own chain at that scale')
for s in (1.5,2.0,2.5,3.0):
    n=20000
    a=np.minimum(1.0,s/P)
    Z=np.zeros(n); 
    # also track log phi of truncation at thresholds 2^k
    LP={k:np.zeros(n) for k in ks}
    for i in range(0,len(P),1000):
        blk=(rng.random((n,len(P[i:i+1000])))<a[i:i+1000])
        Z+=blk@lam[i:i+1000]
        for k in ks:
            msk=(P[i:i+1000]<=2**k)
            if msk.any(): LP[k]+=blk[:,msk]@logphi[i:i+1000][msk]
    ok=(Z>0.05)&(Z<2.8)
    row=[];row2=[]
    for k in ks:
        h=2.0**-k
        d=(Fg(Z[ok]+h)-Fg(Z[ok]-h))/(2*h)
        own=eg/(k*math.log(2))/np.exp(LP[k][ok])/h   # own-chain spike density estimate M(1/h)/(phi h)
        q=np.quantile(d,[.25,.5,.75]); row.append((k,)+tuple(np.round(q,3)))
        light=own<0.05
        q2=np.quantile(d[light],[.25,.5,.75]); row2.append((k,round(light.mean(),3))+tuple(np.round(q2,3)))
    print(' s=',s,'all  :',row); print('       light:',row2)
