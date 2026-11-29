# Check Proposition 6: c_h(t) vs I_h/(t log(1/t)), F(u) approximated by M(Q_u) (Lemma 2), primes to 2e7
import numpy as np, math
N=20_000_000
sv=np.ones(N+1,bool); sv[:2]=False
for i in range(2,int(N**.5)+1):
    if sv[i]: sv[i*i::i]=False
P=np.nonzero(sv)[0].astype(np.float64); lam=-np.log1p(-1/P); Mc=np.cumprod(1-1/P)
eg=math.exp(-0.5772156649)
def F(u):
    u=np.asarray(u,float); out=np.empty_like(u)
    big=u>lam[-1]
    # Q_u = max prime with lam_p > u ; lam decreasing
    idx=np.searchsorted(-lam, -u[big], side='left')-1   # last index with lam>u
    out[big]=np.where(idx>=0, Mc[np.maximum(idx,0)], 1.0)
    out[~big]=eg/np.log(1/np.maximum(u[~big],1e-300))
    return out
for t,h in ((1e-4,1e-5),(1e-4,3e-6),(1e-5,1e-6),(1e-5,1e-7),(2e-6,1e-7),(1e-3,1e-4),(1e-3,1e-5)):
    m=(lam>t)&(lam<=t+h)
    c=(F(t+h-lam[m])/(P[m]-1)).sum()
    us=(np.arange(20000)+0.5)/20000*h
    I=F(us).mean()*h
    print('t=%g h=%g primes=%d  c_h=%.4e  I_h/(t log 1/t)=%.4e ratio=%.3f  (h/t=%.2g, h/t^2=%.3g)'%(t,h,m.sum(),c,I/(t*math.log(1/t)),c/(I/(t*math.log(1/t))),h/t,h/t**2))
