# Local density experiments on the gridded CDF of Y = -log(phi(n)/n) (primes up to W = 1e5, grid 1e-6).
import numpy as np
cdf = np.load('cdf_W100000.npy'); delta = 1e-6
def mass(a, b):  # nu((a,b]) by grid lookup
    ia = np.clip((np.asarray(a) / delta).astype(np.int64), 0, len(cdf) - 1)
    ib = np.clip((np.asarray(b) / delta).astype(np.int64), 0, len(cdf) - 1)
    return cdf[ib] - cdf[ia]
rng = np.random.default_rng(1)
ks = np.arange(3, 14)
# 1. Lebesgue-random points: symmetric density at scale 2^-k
ys = rng.uniform(0.4, 1.6, 20000)
D = np.array([mass(ys - 2.0 ** -k, ys + 2.0 ** -k) / (2 * 2.0 ** -k) for k in ks])
print('scale k, median density, mean density, quantiles 10/90 at Lebesgue-random points')
for i, k in enumerate(ks):
    q = np.quantile(D[i], [0.1, 0.5, 0.9])
    print(k, round(q[1], 4), round(D[i].mean(), 4), round(q[0], 4), round(q[2], 4))
inc = np.log(D[1:] / D[:-1])
print('increments log d_{k+1}/d_k: median |inc|*k per scale:')
for i, k in enumerate(ks[:-1]):
    print(k, round(np.median(np.abs(inc[i])) * k, 3), 'mean inc*k', round(np.mean(inc[i]) * k, 3), 'median inc*k', round(np.median(inc[i]) * k, 3))
# 2. Greedy steering: nested intervals, choose the flattest sub-interval whose density is on the target side.
def steer(y0, target, L=4, cells=8, kmax=13):
    lo, hi = y0, y0 + 2.0 ** -3
    out = []
    for step in range(20):
        ln = (hi - lo) / L
        if ln < 2.0 ** -kmax: break
        cands = []
        for j in range(2 * L - 1):          # half-overlapping candidates
            a = lo + j * ln / 2; b = a + ln
            d = mass(a, b) / ln
            cs = np.array([mass(a - ln + i * 3 * ln / cells / 3 * 1.0, a - ln + (i + 1) * ln / cells * 1.0) for i in range(0)])  # unused
            sub = np.array([mass(a + i * ln / cells, a + (i + 1) * ln / cells) / (ln / cells) for i in range(-cells, 2 * cells)])
            flat = np.max(np.abs(sub / d - 1))   # flatness on the tripled interval
            cands.append((a, b, d, flat))
        cur = mass(lo, hi) / (hi - lo)
        # prefer candidates that are flat; among the flattest half choose density closest to target
        cands.sort(key=lambda c: c[3])
        best = min(cands[:max(2, len(cands) // 2)], key=lambda c: abs(np.log(c[2] / target)))
        lo, hi = best[0], best[1]
        out.append((round(-np.log2(hi - lo), 1), round(best[2], 4), round(best[3], 3)))
    return (lo + hi) / 2, out
for y0, target in [(0.7, 0.8), (1.0, 0.6), (1.3, 0.3), (0.5, 1.0)]:
    y, out = steer(y0, target)
    print('steer from', y0, 'target', target, '-> y =', round(y, 6)); print('  (log2 1/len, density, flatness):', out)
    # one-sided densities at the final point
    hs = 2.0 ** -np.arange(4, 14)
    print('  right:', np.round(mass(y, y + hs) / hs, 3)); print('  left :', np.round(mass(y - hs, y) / hs, 3))
