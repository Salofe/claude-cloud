# Survival statistics: number N_k of points y on the grid lo + i*2^-K0 ... (we use all cells of size 2^-k) such that
# the one-sided (or two-sided) densities at ALL scales 2^-j, j=j0..k, lie in a band [a,b].
import numpy as np, math
cdf = np.load('/home/user/claude-cloud/lefttosolve/moonshots/prize-run2-2026-11-28/erdos50/cdf_W100000.npy'); delta=1e-6
def F(y):
    s=np.asarray(y)/delta; i=np.floor(s).astype(np.int64); f=s-i
    return cdf[i]*(1-f)+cdf[i+1]*f
lo,hi=0.3,1.5; j0=4; K=16
fine=2.0**-K
ys=lo+np.arange(int((hi-lo)/fine))*fine
Fy=F(ys)
R={};L={}
for j in range(j0,K+1):
    h=2.0**-j
    R[j]=(F(ys+h)-Fy)/h; L[j]=(Fy-F(ys-h))/h
for (a,b) in [(0.285,1.14),(0.38,0.86),(0.45,0.72)]:
    for mode in ['right','both']:
        ok=np.ones(len(ys),bool); prev=None
        out=[]
        for j in range(j0,K+1):
            ok&=(R[j]>=a)&(R[j]<=b)
            if mode=='both': ok&=(L[j]>=a)&(L[j]<=b)
            # count cells of size 2^-j containing at least one surviving fine point
            cells=np.unique(((ys[ok]-lo)/2.0**-j).astype(np.int64))
            frac=ok.mean()
            out.append((j,len(cells),frac))
        print('band [%.3f,%.3f] %s:'%(a,b,mode))
        print('   j: surviving cells of size 2^-j | Lebesgue fraction of surviving points | ratio frac_j/frac_{j-1}')
        pf=None
        for j,c,f in out:
            print('  %2d: %7d | %.3e | %s'%(j,c,f,('%.3f'%(f/pf)) if pf else '-'))
            pf=f if f>0 else None
