# Tests: (1) spike function F(r) vs M(Q_r); (3) Lebesgue-typical one-sided densities; (5) product-measure points
import numpy as np, math
D='/home/user/claude-cloud/lefttosolve/moonshots/prize-run2-2026-11-28/erdos50/'
cdf=np.load(D+'cdf_W100000.npy'); delta=1e-6
W=100000
sv=np.ones(W+1,bool); sv[:2]=False
for i in range(2,int(W**.5)+1):
    if sv[i]: sv[i*i::i]=False
P=np.nonzero(sv)[0]; lam=-np.log(1-1/P); Mcum=np.cumprod(1-1/P)
def Fg(y): return cdf[np.clip((np.asarray(y)/delta).astype(np.int64),0,len(cdf)-1)]
print('(1) spike: r, F_W(r), M(Q_r), ratio, e^-g/log(1/r)')
eg=math.exp(-0.5772156649)
for j in range(1,14):
    r=2.0**-j*0.9
    idx=np.nonzero(lam>r)[0]
    MQ=Mcum[idx[-1]] if len(idx) else 1.0
    print(j, round(float(Fg(r)),5), round(MQ,5), round(float(Fg(r))/MQ,4), round(eg/math.log(1/r),5))
rng=np.random.default_rng(7)
ys=rng.uniform(0.4,1.6,200000)
print('(3) Lebesgue-random y: k, mean R-dens, median, q10, q90, P(d>3), P(d>10), median*k')
for k in range(3,14):
    h=2.0**-k
    d=(Fg(ys+h)-Fg(ys))/h
    q=np.quantile(d,[.1,.5,.9])
    print(k, round(d.mean(),3), round(q[1],4), round(q[0],4), round(q[2],3), round((d>3).mean(),4), round((d>10).mean(),5), round(q[1]*k,3))
print('(5) product-measure points Z~Bernoulli(min(1,s/p)), p<=1e5: median/quantiles of symmetric density by k')
for s in (0.5,1.0,2.0,4.0,8.0):
    n=4000
    a=np.minimum(1.0,s/P)
    Z=np.zeros(n)
    for i in range(0,len(P),2000):
        blk=rng.random((n,len(P[i:i+2000])))<a[i:i+2000]
        Z+=blk@lam[i:i+2000]
    ok=(Z>0.05)&(Z<2.8)
    Zs=Z[ok]
    out=[]
    for k in (4,6,8,10,12,13):
        h=2.0**-k
        d=(Fg(Zs+h)-Fg(Zs-h))/(2*h)
        out.append((k, round(float(np.median(d)),3), round(float(np.quantile(d,.9)),2)))
    print(' s=',s,'n=',ok.sum(),'mean Z',round(float(Zs.mean()),3), out)
