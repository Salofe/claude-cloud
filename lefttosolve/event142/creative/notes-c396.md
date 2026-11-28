# notes-c396 — witness search for Erdos396.erdos_396.R1.H2.R1.H2 (18 consecutive factors)

Goal: n with n(n-1)...(n-17) | C(2n,n). Status: PARTIAL so far (no witness). Search running in creative/run (see 'How to resume').

## Facts checked
- OEIS A375077 fetched 28 Nov: last term a(16) = 20021368432952099 (17 factors). No a(17) known.
- Dehorty gist: exhaustive sieve ~1.4e9 n/s on a 16-thread desktop (about 1e8 n/s per thread).
  a(17) expected near 1e17..1e18 => exhaustive needs ~1e9..1e10 thread-seconds. Hopeless here (2 cores x 3 h = 2e4).

## Plan
1. Measure pass rates in the pentagonal family n = t(3t-1)/2 + c (7 split shifts).
2. Look for extra structure (see sections below).

## Measurements (28 Nov, 21:00-21:25 UTC)
- Known witnesses k=13..16 factored (fac.py): no visible structure; most shifts are far smoother than sqrt(n)
  (largest prime typically 1e-3..0.3 of sqrt(n)); 2-3 shifts per witness have a prime in (sqrt(n), sqrt(2n)).
- Monte Carlo (mc1.c, exact factoring, T = 1e9, n ~ 1.5e18..6e18, 2e5 samples):
  * random n: each shift passes (large primes) with rate 0.121 +- 0.001.
  * pentagonal family n = t(3t-1)/2 + c: split shifts pass at 0.34..0.51 each (product 1.9e-3), but they are
    correlated: all 7 split shifts pass jointly at 8.25e-4 (165/2e5).
  * generic shifts in the family pass at only 0.103..0.111 (not 0.121): the split shifts take all the
    divisibility by small primes (pentagonal residues mod p), so the generic shifts are rougher.
    Product over the 11 generic shifts = 2.2e-11.
  * => success probability per candidate (t, c, sign) about 8.25e-4 * 2.2e-11 = 1.8e-14 (was guessed 3e-13).
- Carry rule for a large prime p of a split factor (derived, used in the sieve): with y1=(s-w)/2, y2=(s+w)/2,
  n - j = y1*y2/6, p | y, sigma = y/p, X = sigma*(p*sigma +- w) mod 6p; carry at position 2 iff X > 3p.
  For p much larger than sigma this depends only on sigma mod 12 and the sign: half of the 14 factors are
  "hostile" (may not contain a large prime), whatever the class of s mod 12 (6, 7 or 8 friendly of 14).

## Program pent396.c (this directory)
- Stage 1: segmented sieve on the integer line y (all 14 split factors of a given s are among 20 consecutive y),
  exact carry test for every prime >= 1024 of each factor (smaller primes are verified at the end).
- Stage 2: for each survivor and c in {0,1,2}: trial division < 2048 via n mod p, Miller-Rabin on cofactors
  (prime cofactor > sqrt(2n) => reject), then bounded Brent rho rounds (128-bit Montgomery), exact Kummer check
  of every prime found, final full verification of all 18 shifts and all primes (verify_full).
- Validation: K=6 on y in [3e5,1.3e6): 113 witnesses, identical to the Python brute force (bf.py + fac.py).

## Results after the first engineering pass (21:20-21:40 UTC)
- pent396.c = v1 (reference), pent396v2.c (2x faster), pent396v3.c (current; another 20%). All three give identical
  counts on test ranges. Validation of v3: K=6 witness list on y in [3e5,1.3e6) identical to brute force (113);
  stage-1 survivor set on y in [1e7,1.015e7) identical to an exact Python computation (134 values of s).
- Stage-1 survival (all 14 split factors pass for primes >= 1024): 9.5e-4 .. 1.07e-3 per s (y = 1e9 .. 3e13).
  By class of s mod 12: 11 -> 1.84e-3, 1 -> 8.3e-4, 7 -> 8.8e-4, 5 -> 3.4e-4 (8, 7, 7, 6 friendly factors).
- Exact generic statistics among stage-1 survivors (measure mode, y = 5e9, n ~ 4e18, 383433 (s,c) candidates):
  mean pass rate 0.1052 per generic shift; histogram of number passing (0..7): 112440 146365 86110 30346 7008
  1030 118 16 (binomial would give 112890 145980 85820 30268 7117 1171 138 11.6).
  Pairwise ratio P(j and j')/(P(j)P(j')) = 0.9927 overall (231602 pairs) -> under a pairwise model the joint
  probability of all 11 is about 0.9927^55 = 0.67 times the product: 0.67 * 0.1052^11 = 1.2e-11.
  (Same effect explains why the known least witnesses are 3-7x later than 0.121^-K.)
- => p0 = P(witness) per candidate (s,c) ~ 1e-3 * 1.2e-11 ~ 1.1e-14 at n ~ 4e18, somewhat less for larger n.
  One witness expected per ~1e14 candidates, i.e. y up to ~5e13 (s ~ 1e14, n ~ 4e26).
- Throughput of v3 on this VM (one core, machine loaded): 46 ns per y at y = 1e11, 52 ns at 3e12, 79 ns at 3e13
  (2 candidates per y).  Stage 1 (sieve + scan) is ~78% of the time, stage 2 ~22%.
- => cost of one expected witness: about 5e13 y * 60-80 ns = 3e6 .. 4e6 core-seconds on this VM (35-45 core-days).
  This session has ~1.5e4 core-seconds => chance of a witness here well under 1%.
