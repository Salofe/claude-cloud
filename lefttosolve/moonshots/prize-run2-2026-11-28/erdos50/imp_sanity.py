# Sanity checks: (1) spike lemma constant, (2) Theorem 1 forward direction at finite scale: nu_Q vs nu on windows of length R/Q.
import numpy as np, math
E = '/home/user/claude-cloud/lefttosolve/moonshots/prize-run2-2026-11-28/erdos50/'
cdf = np.load(E + 'cdf_W100000.npy'); delta = 1e-6; G = len(cdf)
def F(y): return cdf[np.clip(np.rint(np.asarray(y)/delta).astype(np.int64), 0, G-1)]
ps = [p for p in range(2, 5000) if all(p % q for q in range(2, int(p**0.5)+1))]
lam = {p: -math.log1p(-1.0/p) for p in ps}
print('(1) spike: phi(m)*log(4/d)*nu([s_m,s_m+d])  (lemma: >= 0.18 for d <= 4/P+(m))')
for m in [(2,), (3,), (2,3), (5,), (2,3,5), (7,11), (2,3,5,7), (13,)]:
    s = sum(lam[p] for p in m); phi = 1
    for p in m: phi *= p-1
    row = []
    for d in [1e-2, 1e-3, 1e-4, 3e-5]:
        if d <= 4.0/max(m): row.append(round(float((F(s+d)-F(s-delta))*phi*math.log(4/d)), 3))
    print('  m=', m, 's_m=%.5f' % s, row)
print('(2) nu_Q((y,y+R/Q]) / nu((y,y+R/Q]) at 4000 Lebesgue-random y in [0.5,1.5]; quantiles 5/50/95 and mass-weighted mean ratio')
rng = np.random.default_rng(7); ys = rng.uniform(0.5, 1.5, 4000)
nu = np.zeros(G); nu[0] = 1.0; done = 0
for Q in [64, 256, 1024, 4096]:
    for p in ps:
        if p <= done or p > Q: continue
        s = lam[p]/delta; k = int(s); f = s-k
        new = nu*(1-1.0/p); new[k:] += nu[:G-k]*((1-f)/p); new[k+1:] += nu[:G-k-1]*(f/p); nu = new
    done = Q
    cq = np.cumsum(nu)
    def FQ(y): return cq[np.clip(np.rint(np.asarray(y)/delta).astype(np.int64), 0, G-1)]
    for R in [1.0, 4.0]:
        h = R/Q
        a = FQ(ys+h)-FQ(ys); b = F(ys+h)-F(ys)
        ok = b > 0
        q = np.quantile(a[ok]/b[ok], [0.05, 0.5, 0.95])
        print('  Q=%5d R=%g  ratio quantiles %.3f %.3f %.3f   sum(nu_Q)/sum(nu)=%.3f' % (Q, R, q[0], q[1], q[2], a.sum()/b.sum()))
