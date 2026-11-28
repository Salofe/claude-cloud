# split2a notes (sub-reductions of our pending cores)

- Erdos1052.erdos_1052.R3.H2.R1 (target 39, steps ~19): H1 = unitary perfect n with omega(n) <= 3 are 6, 60, 90 (Subbarao-Warren classification); H2 = bounded v2 on unitary perfect n with omega >= 4. H2 not stronger: given H1 it is equivalent to the target (finitely many exceptions). Reduction ACCEPTED 21:15 UTC, marker WAIT 40713. Lead rule checked: parent module has no lemmas; H1 differs from parent H1.
- H1 proof proofs/Erdos1052.erdos_1052.R3.H2.R1.H1.lean ACCEPTED ~21:25 UTC (helpers upc1052_*, built on our R3.H1 machinery plus a new case analysis (1+a)(1+b)(1+c)=2abc), marker WAIT on the reduction.
1. Erdos396.erdos_396.R3.H2.R2 (target 37; steps ~18) -- reduction ACCEPTED 21:22 UTC, marker WAIT 40138.
   H1: carries_p(p^v m + i) = carries_p(m) when 2i < p, v >= 1 (digit shift). H2: carry inequality at p <= 2k, and for p > 2k
   factor by factor: v_p(n-i) <= carries_p((n-i)/p^v). Main: a prime p > 2k divides at most one n-i, then H1. H2 is
   equivalent to the target via H1 (not stronger).
