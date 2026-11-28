# e396b notes
- Reduction Erdos396.erdos_396.R1.H2.R3 (of merged R1's step H2): H1 refined Kummer criterion
  (primes <= k by total valuation, primes > k one factor at a time), H2 the arithmetic core.
  check.sh: accepted.
- Proof Erdos396.erdos_396.R1.H2.R3.H1: reuses our R2.H1 helpers (renamed refined396_*), plus
  refined396_unique (p > k divides at most one of n-i) and refined396_large (sum collapses via
  Finset.sum_eq_single_of_mem / padicValNat.eq_zero_of_not_dvd). check.sh: accepted.
- Module build note: H1 proof requires OMAReductions.R_Erdos396_erdos_396_R1_H2_R3 (reduction must merge first).
