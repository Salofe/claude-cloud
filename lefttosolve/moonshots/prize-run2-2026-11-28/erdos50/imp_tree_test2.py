# Split statistic conditioned on the density having been stable over the last 3 levels (excludes spike-dominated cells).
import numpy as np, sys
path = sys.argv[1]; delta = float(sys.argv[2]); kmax = int(sys.argv[3])
a0, a1 = 0.4, 1.65
cdf = np.load(path)
n = int(round((a1-a0)*2**kmax))
pts = a0 + np.arange(n+1)*2.0**-kmax
idx = np.clip(np.rint(pts/delta).astype(np.int64), 0, len(cdf)-1)
masses = {kmax: np.diff(cdf[idx])}
for k in range(kmax-1, 2, -1):
    mm = masses[k+1]; mm = mm[:len(mm)//2*2]; masses[k] = mm[0::2] + mm[1::2]
def dens(k, L):  # density of level-k ancestor for each level-L cell
    d = masses[k]*2.0**k
    return np.repeat(d, 2**(L-k))
for lo, hi in [(0.25, 1.0), (0.1, 0.25)]:
    print('band [%g,%g], stable = levels k-3..k within factor e^0.25 of each other' % (lo, hi))
    print(' k  n_stable  frac_stable_among_band  median(k|xi|)  q90(k|xi|)  P(|xi|>0.2)  P(|xi|>0.5)  mean xi^2 *k')
    for k in range(6, kmax):
        par = masses[k]; N = len(par)
        d0 = par*2.0**k
        ds = [dens(k-j, k)[:N] for j in (1, 2, 3)]
        band = (d0 >= lo) & (d0 <= hi)
        st = band.copy()
        for dj in ds: st &= (np.abs(np.log(np.maximum(dj,1e-300)/np.maximum(d0,1e-300))) < 0.25)
        ch = masses[k+1][:2*N]
        xi = (np.abs(ch[0::2]-ch[1::2])/np.maximum(par,1e-300))[st]
        if len(xi) < 5: print(k, len(xi)); continue
        print('%2d  %6d  %.3f  %.3f  %.3f  %.4f  %.4f  %.3f' % (k, len(xi), st.sum()/max(band.sum(),1), np.median(xi)*k, np.quantile(xi,0.9)*k, (xi>0.2).mean(), (xi>0.5).mean(), (xi**2).mean()*k))
