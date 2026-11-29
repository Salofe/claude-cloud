# Erdos1052.erdos_1052.R3.H1 (Subbarao-Warren finiteness), label upn

Status: ACCEPTED by tools/check.sh (about 87 s), file Erdos1052.erdos_1052.R3.H1.lean in this folder.

Main lemmas (namespace OMA.Helpers), reusable for corollaries:
- upn1052_sum_eq_prod: for 0 < n, the sum of all unitary divisors (n.divisors filtered by d.Coprime (n/d))
  equals the product over n.primeFactors of (1 + p ^ n.factorization p) (powerset bijection, Finset.prod_one_add).
- upn1052_sum_all: that sum = (sum over properUnitaryDivisors n) + n.
- upn1052_formula: IsUnitaryPerfect n gives prod (1 + p^e) = 2 * n.
- upn1052_card: from the formula, n.primeFactors.card <= padicValNat 2 n + 2.
- upn1052_pow_bound: (1+x)^k <= 1 + (2^k - 1) x for x in [0,1].
- upn1052_finite: for each r and rho : Q, finsets of naturals >= 2 of card r with prod (1 + 1/q) = rho are finitely many.
- upn1052_injOn, upn1052_ratio (prod (1 + 1/p^e) = 2), upn1052_main (the H1 statement).
Nothing left.
