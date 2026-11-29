import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2
import Mathlib

/-!
# Two-adic exponent count for unitary perfect numbers

We reduce `Erdos1052.erdos_1052.R2.H1.R2.H2.R2.H3` (a uniform bound on the exponents of the
repeated odd primes) with the classical two-adic count of a unitary perfect number.

Write `n = 2 ^ a * m` with `m` odd. Since the unitary divisor sum is multiplicative,
`2 * n = (1 + 2 ^ a) * ∏ (1 + p ^ e)` over the odd prime powers `p ^ e` exactly dividing `n`,
and `1 + 2 ^ a` is odd. For an odd prime `p`, the two-adic valuation of `1 + p ^ e` is `1`
when `e` is even (odd squares are `1 mod 4`), and equals the valuation of `p + 1` when
`e` is odd (`1 + p ^ e` is `p + 1` times an odd number, because `p ^ 2` is `1` modulo
`2 * (p + 1)`).

- `H1` (lemma): `a + 1` equals the sum over the odd primes `p` of `n` of `1` (even exponent)
  or `v_2(p + 1)` (odd exponent); in particular `n` has at most `a + 1` odd prime factors.
- `H2` (core): the exponent bound of the node, under the additional two-adic count.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R1

/-- Two-adic count: `v_2(n) + 1` is the sum over the odd prime factors `p` of `n` of `1` when
the exponent of `p` is even and `v_2(p + 1)` when it is odd; hence `n` has at most `v_2(n) + 1`
odd prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.factorization 2 + 1 =
        ∑ p ∈ n.primeFactors.erase 2,
          (if n.factorization p % 2 = 0 then 1 else (p + 1).factorization 2) ∧
      (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

/-- Uniform bound on the repeated odd prime exponents, under the hypotheses of the node and the
two-adic count. -/
def H2 : Prop :=
  ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    3 ≤ n.factorization 2 →
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2 →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3 →
    (4 / 3 : ℚ) ≤ ∏ p ∈ S, (1 + (p : ℚ)⁻¹) →
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2,
        (if n.factorization p % 2 = 0 then 1 else (p + 1).factorization 2) →
    ∀ p ∈ R, n.factorization p ≤ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2.H3 := by
  intro h1 h2
  obtain ⟨E, hE⟩ := h2
  exact ⟨E, fun n hn h4 ha hrat hR hS => hE n hn h4 ha hrat hR hS (h1 n hn).1⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R1
