#!/usr/bin/env python3
# verify396.py N [K=18] -- independent exact check that N (N-1) ... (N-K+1) divides C(2N, N).   (Credit: @Salofe)
# Uses Legendre's formula v_p(C(2N,N)) = sum_j floor(2N/p^j) - 2 floor(N/p^j)  (not the carry formula used by the
# search program), big-integer arithmetic only, and its own factorization (trial division + Miller-Rabin + rho).
import sys, math, random
def is_prime(n):
    if n < 2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % p == 0: return n == p
    d, s = n-1, 0
    while d % 2 == 0: d//=2; s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53):
        x = pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x = x*x % n
            if x == n-1: break
        else: return False
    return True
def rho(n):
    while True:
        c = random.randrange(1,n); x = y = random.randrange(n); d = 1; q = 1; k = 0
        while d == 1:
            x = (x*x+c) % n; y = (y*y+c) % n; y = (y*y+c) % n
            q = q*abs(x-y) % n; k += 1
            if k % 200 == 0: d = math.gcd(q, n)
        if d == n:
            d = 1; x = y = random.randrange(n)
            while d == 1:
                x = (x*x+c) % n; y = (y*y+c) % n; y = (y*y+c) % n; d = math.gcd(abs(x-y), n)
        if d != n: return d
def factor(n):
    out = {}; p = 2
    while p < 5000 and p*p <= n:
        while n % p == 0: out[p] = out.get(p,0)+1; n //= p
        p += 1
    st = [n] if n > 1 else []
    while st:
        m = st.pop()
        if m == 1: continue
        if is_prime(m): out[m] = out.get(m,0)+1; continue
        d = rho(m); st.append(d); st.append(m//d)
    return out
def vp_central(p, n):
    v = 0; q = p
    while q <= 2*n:
        v += (2*n)//q - 2*(n//q); q *= p
    return v
N = int(sys.argv[1]); K = int(sys.argv[2]) if len(sys.argv) > 2 else 18
tot = {}
for i in range(K):
    f = factor(N-i)
    chk = 1
    for p,e in f.items(): chk *= p**e; tot[p] = tot.get(p,0)+e
    assert chk == N-i
bad = [(p,e,vp_central(p,N)) for p,e in sorted(tot.items()) if e > vp_central(p,N)]
print('N =', N, ' K =', K, ' primes:', len(tot), ' largest prime:', max(tot), ' isqrt(2N):', math.isqrt(2*N))
if bad:
    print('NOT a witness; failing primes (p, needed, available):', bad[:10]); sys.exit(1)
print('WITNESS CONFIRMED: N(N-1)...(N-%d) divides C(2N,N)' % (K-1))
