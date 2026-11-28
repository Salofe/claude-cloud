# Fine grid CDF of Y: delta=1e-7 on [0,1.7], primes <= 1e5 sequentially, primes in (1e5,2e6] via a short kernel + FFT.
import numpy as np, math, time, sys
delta = 1e-7; ymax = 1.7; G = int(ymax/delta) + 2
W1 = 100000; W2 = 2000000
sieve = np.ones(W2+1, dtype=bool); sieve[:2] = False
for i in range(2, int(W2**0.5)+1):
    if sieve[i]: sieve[i*i::i] = False
primes = np.nonzero(sieve)[0]
nu = np.zeros(G); nu[0] = 1.0
t0 = time.time()
for p in primes[primes <= W1]:
    lam = -math.log1p(-1.0/p); s = lam/delta; k = int(s); f = s-k
    new = nu*(1-1.0/p)
    if k < G: new[k:] += nu[:G-k]*((1-f)/p)
    if k+1 < G: new[k+1:] += nu[:G-k-1]*(f/p)
    nu = new
print('stage1', time.time()-t0, nu.sum(), flush=True)
# tail kernel
K = 4096; ker = np.zeros(K); ker[0] = 1.0
for p in primes[primes > W1]:
    lam = -math.log1p(-1.0/p); s = lam/delta; k = int(s); f = s-k
    new = ker*(1-1.0/p)
    new[k:] += ker[:K-k]*((1-f)/p)
    new[k+1:] += ker[:K-k-1]*(f/p)
    ker = new
print('kernel mass', ker.sum(), 'time', time.time()-t0, flush=True)
from numpy.fft import rfft, irfft
n = 1
while n < G + K: n *= 2
out = irfft(rfft(nu, n)*rfft(ker, n), n)[:G]
out[out < 0] = 0
np.save('cdf_fine.npy', np.cumsum(out))
print('done', time.time()-t0, out.sum())
