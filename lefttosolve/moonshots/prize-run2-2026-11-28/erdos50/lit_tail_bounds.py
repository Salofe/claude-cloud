# Check  (M(R)/M(q)) (1 - 1/(floor(R) r)) <= G_q(r) <= M((1/r)^-)/M(q),  G_q(r) = P(sum_{p>q} eps_p lam_p <= r).
# Only primes p < ~1/r matter for the event up to the tail beyond Pmax, which we include up to Pmax = 2e5.
import numpy as np, math
N=2*10**5
s=np.ones(N+1,bool); s[:2]=False
for i in range(2,int(N**.5)+1):
    if s[i]: s[i*i::i]=False
pr=np.nonzero(s)[0]
def Mf(x,strict=False):
    return float(np.prod(1-1/(pr[pr<x] if strict else pr[pr<=x])))
for q in [10,100,1000]:
    ymax=1.5/q; delta=ymax/400000; Gn=400002
    nu=np.zeros(Gn); nu[0]=1.0
    for p in pr[pr>q]:
        lam=-math.log(1-1/p); sft=lam/delta; k=int(sft); f=sft-k
        if k>=Gn-1:
            nu*=(1-1/p); continue
        new=nu*(1-1/p)
        new[k:]+=nu[:Gn-k]*((1-f)/p); new[k+1:]+=nu[:Gn-k-1]*(f/p)
        nu=new
    cdf=np.cumsum(nu)
    print('q=',q,' (primes up to',N,'; grid',delta,')')
    for j in [0,1,2,3,4,5,6]:
        r=(1.0/q)/2**j
        if 1/r>N/8: break
        g=cdf[int(round(r/delta))]
        up=Mf(1/r,strict=True)/Mf(q)
        R=4/r
        lowb=Mf(R)/Mf(q)*(1-1/(math.floor(R)*r))
        print('  r=%.3e  lower %.5f <= G %.5f <= upper %.5f  %s   [G*log(1/r)/log q = %.3f]'%(r,lowb,g,up,'OK' if lowb<=g+1e-6 and g<=up+2e-3 else 'VIOLATION',g*math.log(1/r)/math.log(q)))
