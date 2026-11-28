# notes-c396 — witness search for Erdos396.erdos_396.R1.H2.R1.H2 (18 consecutive factors)

Goal: n with n(n-1)...(n-17) | C(2n,n). Status: IN PROGRESS (started 28 Nov ~20:45 UTC).

## Facts checked
- OEIS A375077 fetched 28 Nov: last term a(16) = 20021368432952099 (17 factors). No a(17) known.
- Dehorty gist: exhaustive sieve ~1.4e9 n/s on a 16-thread desktop (about 1e8 n/s per thread).
  a(17) expected near 1e17..1e18 => exhaustive needs ~1e9..1e10 thread-seconds. Hopeless here (2 cores x 3 h = 2e4).

## Plan
1. Measure pass rates in the pentagonal family n = t(3t-1)/2 + c (7 split shifts).
2. Look for extra structure (see sections below).
