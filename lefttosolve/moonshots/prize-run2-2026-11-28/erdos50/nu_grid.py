# Distribution of Y = -log(phi(n)/n) = sum_p eps_p * lam_p, eps_p ~ Bernoulli(1/p), lam_p = -log(1-1/p).
# Exact convolution on a grid (linear interpolation of shifts). Saves the CDF for local-density experiments.
import numpy as np, sys, math, time
W = int(sys.argv[1]) if len(sys.argv) > 1 else 100000
delta = float(sys.argv[2]) if len(sys.argv) > 2 else 1e-6
ymax = 3.0
G = int(ymax / delta) + 2
sieve = np.ones(W + 1, dtype=bool); sieve[:2] = False
for i in range(2, int(W ** 0.5) + 1):
    if sieve[i]: sieve[i * i::i] = False
primes = np.nonzero(sieve)[0]
nu = np.zeros(G); nu[0] = 1.0
t0 = time.time()
for p in primes:
    lam = -math.log(1 - 1 / p)
    s = lam / delta; k = int(s); f = s - k
    new = nu * (1 - 1 / p)
    if k < G:
        new[k:] += nu[:G - k] * ((1 - f) / p)
    if k + 1 < G:
        new[k + 1:] += nu[:G - k - 1] * (f / p)
    nu = new
print('primes', len(primes), 'mass kept', nu.sum(), 'time', time.time() - t0)
np.save('cdf_W%d.npy' % W, np.cumsum(nu))
