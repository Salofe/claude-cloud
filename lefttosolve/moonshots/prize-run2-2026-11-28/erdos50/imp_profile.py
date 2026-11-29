# Height profile of the Q-smooth kernels in windows (y, y+1/Q]: fraction of nu_Q-mass on kernels with phi(m) <= Q^b.
# Mean-field/Dickman prediction for typical windows: 1 - rho(b) (0 at b=1, 0.223 at 1.25, 0.405 at 1.5, 0.693 at 2).
# Unconditioned (mass-weighted) profile: e^-gamma * int_0^b rho  (0.561, 0.690, 0.781, 0.906).
import numpy as np, math, sys
Q = int(sys.argv[1]); bmax = float(sys.argv[2])
delta = 1e-6; G = 3000002
ps = [p for p in range(2, Q+1) if all(p % q for q in range(2, int(p**0.5)+1))]
PhiMax = Q**bmax
S = np.zeros(1); PH = np.ones(1)
nu = np.zeros(G); nu[0] = 1.0
for p in ps:
    lam = -math.log1p(-1.0/p)
    ok = PH*(p-1) <= PhiMax
    S = np.concatenate([S, S[ok]+lam]); PH = np.concatenate([PH, PH[ok]*(p-1)])
    s = lam/delta; k = int(s); f = s-k
    new = nu*(1-1.0/p); new[k:] += nu[:G-k]*((1-f)/p); new[k+1:] += nu[:G-k-1]*(f/p); nu = new
M = float(np.prod([1-1.0/p for p in ps]))
print('Q', Q, 'kernels with phi <= Q^%.2f:' % bmax, len(S), 'M(Q) log Q e^gamma =', round(M*math.log(Q)*1.781, 3))
o = np.argsort(S); S = S[o]; PH = PH[o]
cq = np.cumsum(nu)
rng = np.random.default_rng(3); ys = rng.uniform(0.5, 1.5, 6000); h = 1.0/Q
tot = cq[np.rint((ys+h)/delta).astype(np.int64)] - cq[np.rint(ys/delta).astype(np.int64)]
i0 = np.searchsorted(S, ys, 'right'); i1 = np.searchsorted(S, ys+h, 'right')
bs = [b for b in (0.9, 1.0, 1.25, 1.5, 1.75, 2.0) if b <= bmax + 1e-9]
dens = tot*Q
print('window density quantiles 10/50/90:', np.round(np.quantile(dens, [0.1, 0.5, 0.9]), 3))
print(' b   median frac   q25   q75   mass-weighted   | typical windows only (no kernel with phi<=Q/ln Q): median frac')
for b in bs:
    w = np.where(PH <= Q**b, M/PH, 0.0); cw = np.concatenate([[0.0], np.cumsum(w)])
    part = cw[i1] - cw[i0]
    if b == bs[0]:
        wl = np.where(PH <= Q/math.log(Q), 1.0, 0.0); cl = np.concatenate([[0.0], np.cumsum(wl)]); typ = (cl[i1]-cl[i0]) == 0
    fr = part/np.maximum(tot, 1e-300)
    print(' %.2f  %.3f  %.3f  %.3f   %.3f   | %.3f  (n typical = %d)' % (b, np.median(fr), np.quantile(fr, .25), np.quantile(fr, .75), part.sum()/tot.sum(), np.median(fr[typ]), typ.sum()))
