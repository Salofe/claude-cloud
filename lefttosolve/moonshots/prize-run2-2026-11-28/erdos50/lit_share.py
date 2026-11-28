# Test: share of nu-mass lying in windows of length h that contain a low-height kernel (phi(k) <= Phi).
import numpy as np, math, sys
cdf = np.load('/home/user/claude-cloud/lefttosolve/moonshots/prize-run2-2026-11-28/erdos50/cdf_W100000.npy'); delta=1e-6
def F(y):
    s=np.asarray(y)/delta; i=np.floor(s).astype(np.int64); f=s-i
    return cdf[i]*(1-f)+cdf[i+1]*f
def primes_upto(n):
    s=np.ones(n+1,bool); s[:2]=False
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=False
    return np.nonzero(s)[0]
def kernels(Phi):
    P=primes_upto(int(Phi)+2)
    out=[]
    def rec(idx,phi,s):
        out.append((s,phi))
        for j in range(idx,len(P)):
            p=int(P[j])
            if phi*(p-1)>Phi: break
            rec(j+1,phi*(p-1),s-math.log(1-1/p))
    rec(0,1,0.0)
    return np.array(out)
lo,hi=0.3,1.5
eg=math.exp(0.5772156649)
for k in [8,10,12,14]:
    h=2.0**-k; x=k*math.log(2)
    n=int((hi-lo)/h)
    a=lo+np.arange(n)*h
    m=F(a+h)-F(a)
    tot=m.sum()
    for fac in [1.0,1/4,1/16,1/64]:
        Phi=fac/h
        K=kernels(Phi)
        s=K[:,0]; s=s[(s>lo)&(s<lo+n*h)]
        idx=np.unique(((s-lo)/h).astype(int))
        mask=np.zeros(n,bool); mask[idx]=True
        print('k=%d Phi=%.3g/h  kernels in region %d  windows hit %.4f  mass share in hit windows %.4f   density hit %.3f  nohit %.4f  (overall %.3f)'%(k,fac,len(s),mask.mean(),m[mask].sum()/tot, m[mask].sum()/(mask.sum()*h), m[~mask].sum()/((~mask).sum()*h), tot/(n*h)))
