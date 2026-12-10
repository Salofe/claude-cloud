import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2
import Mathlib

/-!
# The 2-adic balance of a unitary perfect number, and the bound on repeated odd primes

Write `n = 2 ^ a * m` with `m` odd. The unitary divisor sum is `∏ (1 + p ^ e)` over the prime
powers `p ^ e` exactly dividing `n`, and it equals `2 n`. Comparing the exponents of `2` on both
sides gives the classical 2-adic balance (Subbarao and Warren, 1966): the factor `1 + 2 ^ a` is
odd, and the odd prime powers supply exactly `a + 1` factors of `2`,

  `a + 1 = ∑_{p ∈ S} v_2 (1 + p) + ∑_{q ∈ R} v_2 (1 + q ^ e_q)`,

where `S` are the odd primes exactly dividing `n` and `R` are the repeated odd primes. Each term
is at least `1`, so in particular `R.card + S.card ≤ a + 1`.

* `H1`: the exact 2-adic balance for every unitary perfect number.
* `H2`: the remaining core, the uniform bound on `R.card` from the parent step `H3`, which may
  now also use the 2-adic balance.

Credit: @Salofe
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R1

/-- The 2-adic balance: the exponent of `2` in `n`, plus one, is the total exponent of `2` in
the factors `1 + p ^ e` contributed by the odd prime powers exactly dividing `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    n.factorization 2 + 1 =
      (∑ p ∈ S, (1 + p).factorization 2) +
        ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2

/-- The remaining core: a uniform bound on the number of repeated odd primes, under the
hypotheses of the parent step together with the 2-adic balance. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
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
      (∑ p ∈ S, (1 + p).factorization 2) +
        ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2 →
    R.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2.H3 := by
  rintro h1 ⟨K, hK⟩
  exact ⟨K, fun n hn h4 ha hrat hR hS => hK n hn h4 ha hrat hR hS (h1 n hn)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R1
