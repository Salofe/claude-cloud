# Numerical test of Lemma 3(b) and Lemma 4 on random windows.
import numpy as np, math
cdf = np.load('/home/user/claude-cloud/lefttosolve/moonshots/prize-run2-2026-11-28/erdos50/cdf_W100000.npy'); delta=1e-6
G=len(cdf)
def primes_upto(n):
    s=np.ones(n+1,bool); s[:2]=False
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=False
    return np.nonzero(s)[0]
PR=primes_upto(5000)
def cdfR(R):
    nu=np.zeros(G); nu[0]=1.0
    for p in PR[PR<=R]:
        lam=-math.log(1-1/p); s=lam/delta; k=int(s); f=s-k
        new=nu*(1-1/p)
        new[k:]+=nu[:G-k]*((1-f)/p); new[k+1:]+=nu[:G-k-1]*(f/p)
        nu=new
    return np.cumsum(nu)
def val(c,y):
    s=np.asarray(y)/delta; i=np.floor(s).astype(np.int64); f=s-i
    return c[i]*(1-f)+c[i+1]*f
def M(t,strict=False):
    q=PR[PR<t] if strict else PR[PR<=t]
    return float(np.prod(1-1/q))
rng=np.random.default_rng(5)
for R in [256,1024,4096]:
    cR=cdfR(R)
    # Lemma 3(b): nu_R((a,b]) <= nu((a,b+dl]) / (1 - 1/(floor(R) dl))
    worst=-1e9; n=0
    for dl in [2.5/R,8/R,32/R]:
        for L in [2.0**-6,2.0**-8,2.0**-10]:
            a=rng.uniform(0.2,1.8,20000); b=a+L
            lhs=val(cR,b)-val(cR,a)
            rhs=(val(cdf,b+dl)-val(cdf,a))/(1-1/(math.floor(R)*dl))
            mk=rhs>1e-7; r=lhs[mk]/rhs[mk]; worst=max(worst,r.max()); n+=int(mk.sum()); assert (lhs-rhs).max()<1e-9
    print('R=%d Lemma 3(b): max of lhs/rhs over %d windows = %.4f (must be <= 1)'%(R,n,worst))
    # Lemma 4: nu((z,z+h]) <= M((1/h)^-)/M(Q) * nu_Q((z,z+h]) + 4 nu((z,z+4/Q]),  Q=R
    worst=-1e9; tight=[]
    for h in [4.0/R,16.0/R,64.0/R,256.0/R]:
        z=rng.uniform(0.2,2.0,20000)
        lhs=val(cdf,z+h)-val(cdf,z)
        main=M(1/h,strict=True)/M(R)*(val(cR,z+h)-val(cR,z))
        tail=3*(val(cdf,z+4.0/R)-val(cdf,z))
        r=lhs/np.maximum(main+tail,1e-300); worst=max(worst,r.max())
        tight.append((h*R,float(np.median(lhs/np.maximum(main,1e-300))),float(np.median(tail/np.maximum(lhs,1e-300)))))
    print('     Lemma 4   : max of lhs/rhs = %.4f (must be <= 1); (h*Q, median lhs/main, median tail/lhs):'%worst,[(a,round(b,3),round(c,3)) for a,b,c in tight])
