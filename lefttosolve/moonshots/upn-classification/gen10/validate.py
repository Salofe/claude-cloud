# Validation of gen10/policy.py.  usage: nice -n 15 python3 -I validate.py [ntrials] > validation.txt
# (a) k = 2..6 against a plain brute force, k = 7, 8, 9 none;  (b) planted states (STD and DEF) + mutation tests;
# (c) guided run along the known 12-part unitary perfect number;  (d) k = 10: zero survivors.
import sys, random, time
from math import gcd, prod
sys.path.insert(0, sys.path[0] if sys.path and sys.path[0] else '.')
import policy

def is_pp(q):
    p = 2
    while p * p <= q:
        if q % p == 0:
            while q % p == 0: q //= p
            return q == 1
        p += 1
    return q > 1

def brute(k):
    """plain sorted search over pairwise coprime integers >= 2 (loop bound + gcd + ratio room only)"""
    sols = []
    def lev(j, P, m, N, D, ch):
        if j == 1:
            if D < N and D % (N - D) == 0:
                e = D // (N - D)
                if e >= m and gcd(e, P) == 1: sols.append(ch + [e])
            return
        q = m
        while (q + 1)**j * D >= N * q**j:
            if (q + 1) * D < N * q and gcd(q, P) == 1: lev(j - 1, P * q, q + 1, N * q, D * (q + 1), ch + [q])
            q += 1
    lev(k, 1, 2, 2, 1, [])
    return sorted(sorted(x) for x in sols if all(is_pp(t) for t in x))

def pp_survivors(s):
    return sorted(set(tuple(p) for _, p in s.survivors if all(is_pp(t) for t in p)))

ok_all = True
def check(cond, msg):
    global ok_all
    print(('PASS  ' if cond else 'FAIL  ') + msg)
    if not cond: ok_all = False

t0 = time.time()
print('== (a) small k: policy.py survivors (prime-power ones) vs brute force')
expect = {2: [[2, 3]], 3: [[2, 5, 9], [3, 4, 5]], 4: [], 5: [[3, 5, 7, 13, 64]], 6: []}
for k in range(2, 7):
    b = brute(k); s = policy.run(k); mine = [list(x) for x in pp_survivors(s)]
    check(b == expect[k] and mine == b, 'k=%d brute %s policy %s (all survivors: %d) steps %d' % (k, b, mine, s.nsurv, s.steps))
for k in (7, 8, 9):
    s = policy.run(k)
    check(s.nsurv == 0, 'k=%d survivors %d steps %d' % (k, s.nsurv, s.steps))

# ---------------------------------------------------------------- (b) planted states
primes = [p for p in range(3, 400) if all(p % d for d in range(2, int(p**.5) + 1))]
small = [p for p in primes if p < 100]

def make_state(rng, kind):
    """returns (R, P0, D0) with R pairwise coprime prime powers, P0 coprime to R, D0 = 2 P0 prod R / prod(1+R)"""
    j = rng.randint(1 if kind == 'DEF' else 2, 6)
    ps = rng.sample(primes, j)
    R = [p**rng.choice([1, 1, 1, 2, 3]) for p in ps]
    big = None
    if rng.random() < 0.6:                       # one part is a large power of a small prime
        p = rng.choice(small)
        if all(x % p for x in R):
            R[0] = p**rng.randint(3, 45); big = R[0]
    if rng.random() < 0.7:                       # the power of two is among the remaining parts
        R[-1] = 2**(rng.randint(1, 12) if rng.random() < 0.6 else rng.randint(13, 90))
    if len(set(R)) < len(R): return None
    Q = prod(1 + x for x in R); M = 2 * prod(R)
    P0 = Q // gcd(Q, M)
    for p in rng.sample(primes, rng.randint(0, 2)):
        if all(x % p for x in R): P0 *= p
    if any(gcd(P0, x) > 1 for x in R): return None
    if (2 * P0 * prod(R)) % Q: return None
    return R, P0, 2 * P0 * prod(R) // Q

def prime_of(q):
    p = 2
    while q % p: p += 1
    return p

def planted_cases(n, seed):
    rng = random.Random(seed); cases = []
    while len(cases) < n:
        kind = 'STD' if len(cases) % 2 == 0 else 'DEF'
        st = make_state(rng, kind)
        if st is None: continue
        R, P0, D0 = st
        if kind == 'STD':
            cases.append(('STD', R, P0, D0, rng.randint(2, min(R)), None, None))
        else:
            y = rng.choice(R); r = prime_of(y); e = 0; t = y
            while t > 1: t //= r; e += 1
            y0 = r**rng.randint(1, e) if rng.random() < 0.7 else y
            S = [x for x in R if x != y]
            m = rng.randint(2, min(S)) if S else 2
            cases.append(('DEF', R, P0, D0, m, r, y0))
    return cases

def run_case(case, mut=None, cap=200000):
    kind, R, P0, D0, m, r, y0 = case
    s = policy.Search(); s.cap = cap; s.mut = mut
    try:
        if kind == 'STD': s.node(len(R), P0, m, D0)
        else: s.dnode(len(R) - 1, P0, m, D0, r, y0)
    except OverflowError:
        return None, s
    return any(sorted(p) == sorted(R) for _, p in s.survivors), s

ntr = int(sys.argv[1]) if len(sys.argv) > 1 else 700
print('== (b) planted states: %d random cases (half STD, half DEF), cap 200000 steps per run' % ntr)
cases = planted_cases(ntr, 20261210)
found = {'STD': 0, 'DEF': 0}; missing = 0; capped = 0; keys = {}; why = {}; good = []
for case in cases:
    res, s = run_case(case)
    if res is None: capped += 1; continue
    if res:
        found[case[0]] += 1; good.append(case)
        for k_, v in s.lv.items(): keys[k_] = keys.get(k_, 0) + v
        for w, p in s.survivors:
            if sorted(p) == sorted(case[1]): why[w] = why.get(w, 0) + 1
    else:
        missing += 1; print('   MISSING', case)
check(missing == 0 and found['STD'] + found['DEF'] >= 300,
      'planted: found %d STD + %d DEF, missing %d, capped (not counted) %d' % (found['STD'], found['DEF'], missing, capped))
print('   rule that produced the planted survivor:', dict(sorted(why.items())))
print('   steps per key over all planted runs:', dict(sorted(keys.items())))
need = ['dnode', 'dtw', 'd1T', 'd1x', 'd1y', 'dlp2o', 'dlp2e', 'dT3', 'dpv2', 'pv2', 'pv3', 'tw']
check(all(keys.get(k_, 0) > 0 for k_ in need) and all(why.get(w, 0) > 0 for w in ('D0', 'D1X', 'D1Y', 'L1', 'TW')),
      'planted runs exercise the deferred rules (keys %s all > 0; planted solutions found through D0, D1X, D1Y, L1, TW)' % need)
ndef_big = sum(1 for c in good if c[0] == 'STD' and any(x > 10**12 for x in c[1]))
print('   STD cases with a planted part > 10^12 found: %d' % ndef_big)

print('== (b2) mutation tests: each deliberately unsound variant must lose planted solutions')
muts = ['V2', 'DV2', 'OM', 'DOM', 'PVD', 'DFEAS', 'DPLAIN', 'DCHILD', 'DPV', 'DTW', 'D1X', 'D1T', 'D1E', 'D1Y', 'D0',
        'Z2', 'DZ2', 'STR', 'TWJ', 'COF']
for mu in muts:
    lost = 0; cap_ = 0
    for case in good:
        res, s = run_case(case, mu)
        if res is None: cap_ += 1
        elif not res: lost += 1
    check(lost > 0, 'mutation %-7s loses %d of %d planted solutions (capped %d)' % (mu, lost, len(good), cap_))

# ---------------------------------------------------------------- (c) guided run
print('== (c) guided run along 2^18 3 5^4 7 11 13 19 37 79 109 157 313 (12 parts) and 87360 (5 parts)')
for sol in ([3, 7, 11, 13, 19, 37, 79, 109, 157, 313, 625, 262144], [3, 5, 7, 13, 64]):
    s = policy.Search(); s.guide = set(sol); s.cap = 5 * 10**7
    try:
        s.node(len(sol), 1, 2, 1)
        check(any(sorted(p) == sorted(sol) for _, p in s.survivors),
              'guided k=%d: solution is a survivor (steps %d, survivors %d)' % (len(sol), s.steps, s.nsurv))
    except OverflowError:
        check(False, 'guided k=%d hit the step cap' % len(sol))

# ---------------------------------------------------------------- (d) k = 10
print('== (d) k = 10')
s = policy.run(10)
check(s.nsurv == 0, 'k=10 survivors %d, total steps %d' % (s.nsurv, s.steps))
print('   per-key', dict(sorted(s.lv.items())))
print('   longest loops', dict(sorted(s.maxloop.items())))
print('ALL PASS' if ok_all else 'SOME CHECK FAILED', '(%.0f s)' % (time.time() - t0))
