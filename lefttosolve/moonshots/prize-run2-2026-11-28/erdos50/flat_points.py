# Brute-force search for points where both one-sided densities stay nearly constant over scales 2^-4 .. 2^-13.
import numpy as np
cdf = np.load('cdf_W100000.npy'); delta = 1e-6
def F(y): return cdf[np.clip((y / delta).astype(np.int64), 0, len(cdf) - 1)]
ys = np.arange(0.30, 1.40, 1e-6)
ks = np.arange(4, 14)
logs = []
for k in ks:
    h = 2.0 ** -k
    Fy = F(ys)
    logs.append(np.log(np.maximum((F(ys + h) - Fy) / h, 1e-12)))
    logs.append(np.log(np.maximum((Fy - F(ys - h)) / h, 1e-12)))
L = np.array(logs)
spread = L.max(axis=0) - L.min(axis=0); spread[L.min(axis=0) < np.log(0.02)] = 99
order = np.argsort(spread)
print('points searched', len(ys), ' median spread', round(float(np.median(spread)), 3))
print('best spreads (max log-ratio over 2 sides x 10 scales):')
seen = []
for i in order[:4000]:
    if all(abs(ys[i] - s) > 1e-3 for s in seen):
        seen.append(ys[i])
        print(' y=%.6f spread=%.3f density~%.3f' % (ys[i], spread[i], float(np.exp(L[:, i].mean()))), np.round(np.exp(L[:, i]), 3))
    if len(seen) >= 6: break
# fraction of points with spread below thresholds, using only the finest m scales
for m in (10, 6, 4):
    Lm = L[-2 * m:]
    sp = Lm.max(axis=0) - Lm.min(axis=0); sp = sp[Lm.min(axis=0) > np.log(0.02)]
    print('finest', m, 'scales: quantiles of spread 1e-4/1e-3/1e-2/0.5:', np.round(np.quantile(sp, [1e-4, 1e-3, 1e-2, 0.5]), 3))
