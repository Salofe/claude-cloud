# Adversarial tests of the steering heuristic on the dyadic tree of cells.
import numpy as np, sys
path = sys.argv[1]; delta = float(sys.argv[2]); kmax = int(sys.argv[3])
a0, a1 = 0.4, 1.65
cdf = np.load(path)
n = int(round((a1-a0)*2**kmax))
pts = a0 + np.arange(n+1)*2.0**-kmax
idx = np.clip(np.rint(pts/delta).astype(np.int64), 0, len(cdf)-1)
m = np.diff(cdf[idx])           # masses at level kmax
masses = {kmax: m}
for k in range(kmax-1, 3, -1):
    mm = masses[k+1]; mm = mm[:len(mm)//2*2]
    masses[k] = mm[0::2] + mm[1::2]
print('N3: split statistic xi=(mL-mR)/(mL+mR) for parents with density in [0.25,1.0]')
print(' k  frac_parents_in_band  median(k|xi|)  q90(k|xi|)  P(|xi|>4/k)  P(|xi|>0.2)  P(|xi|>0.5)')
for k in range(5, kmax):
    par = masses[k]; ch = masses[k+1][:2*len(par)]
    d = par*2.0**k
    sel = (d >= 0.25) & (d <= 1.0)
    xi = np.abs(ch[0::2]-ch[1::2])[sel]/par[sel]
    print('%2d  %.4f  %.3f  %.3f  %.4f  %.4f  %.4f' % (k, sel.mean(), np.median(xi)*k, np.quantile(xi,0.9)*k, (xi>4.0/k).mean(), (xi>0.2).mean(), (xi>0.5).mean()))
print('N4: survival counts Z_k (cell and all ancestors from level 5 in band D*exp(+-w)); flat = also both neighbours in band at every level')
for D, w in [(0.5,0.1),(0.5,0.2),(0.5,0.4),(0.25,0.2),(1.0,0.2)]:
    for flat in (False, True):
        alive = None; out = []
        for k in range(5, kmax+1):
            d = masses[k]*2.0**k
            ok = (d >= D*np.exp(-w)) & (d <= D*np.exp(w))
            if flat:
                okn = ok.copy(); okn[1:] &= ok[:-1]; okn[:-1] &= ok[1:]; ok = okn
            if alive is None: alive = ok
            else:
                par = np.repeat(alive, 2)[:len(ok)]
                if len(par) < len(ok): par = np.concatenate([par, np.zeros(len(ok)-len(par), bool)])
                alive = ok & par
            out.append(int(alive.sum()))
        r = [round(out[i+1]/out[i],2) if out[i] else 0 for i in range(len(out)-1)]
        print(' D=%.2f w=%.1f flat=%d Z:' % (D, w, flat), out, ' ratios:', r)
