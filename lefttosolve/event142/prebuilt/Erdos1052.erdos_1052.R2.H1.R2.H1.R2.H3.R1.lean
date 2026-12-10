import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R2.H3.R1 of Erdos1052.erdos_1052.R2.H1.R2.H1.R2.H3
-- Credit: @Salofe

/-!
# Erdős 1052: radical of the repeated odd primes, five prime factors classified

The step asks for one bound `B` on the radical `∏ p ∈ R, p` of the odd primes `R` occurring to a
power at least two in a unitary perfect number `n` with at least four odd primes `S` occurring to
the first power (under the divisibility and support constraints listed in the step).

The solutions are split by the number of distinct prime factors of `n`.

* `H1` (a finite classification, a case of Graham 1989 on squarefree odd parts): if `n` has at
  most five distinct prime factors, then `n = 2 ^ 6 * 3 * 5 * 7 * 13 = 87360`. Such an `n` is
  even, so `n = 2 ^ a q₁ q₂ q₃ q₄` with odd primes `q₁ < q₂ < q₃ < q₄` and
  `(1 + 2 ^ a) ∏ (1 + q_i) = 2 ^ (a + 1) ∏ q_i`. The four even factors force `a ≥ 3`, then
  `∏ (1 + 1 / q_i) ≥ 16 / 9` forces `q₁ = 3` and `q₂ ∈ {5, 7}`, bounds `q₃`, and for each
  remaining triple the equation is linear in `q₄` with a bounded power `2 ^ a`.
* `H2` (the open core): the same radical bound for the solutions with at least six distinct
  prime factors, under all hypotheses of the step. The known unitary perfect number
  `146361946186458562560000 = 2 ^ 18 * 3 * 5 ^ 4 * 7 * 11 * 13 * 19 * 37 * 79 * 109 * 157 * 313`
  is of this kind (with `R = {5}`); whether there are infinitely many unitary perfect numbers is
  open.

For `n = 87360` the radical `∏ p ∈ R, p` divides `∏ p ∈ n.primeFactors, p`, which divides `n`, so
the bound `max B 87360` works. `H2` is the step restricted to six or more prime factors, so it is
not stronger than the step.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2_H3_R1

/-- Classification: a unitary perfect number with at least four simple odd prime factors and at
most five distinct prime factors is `87360`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    n.primeFactors.card ≤ 5 → n = 87360

/-- The open core: the step restricted to at least six distinct prime factors. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    6 ≤ n.primeFactors.card →
    4 ≤ S.card →
    3 ≤ n.factorization 2 →
    R.card + 3 ≤ n.factorization 2 →
    (∀ q ∈ R, 2 ≤ n.factorization q) →
    (∏ q ∈ R, q) ^ 2 ∣
      (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q)) * (∏ p ∈ S, (1 + p)) →
    (∀ q ∈ R, q ^ 2 ∣
      (1 + 2 ^ n.factorization 2) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    (∀ p ∈ S, p ≤ (1 + 2 ^ n.factorization 2) * (∏ q ∈ R, (1 + q ^ n.factorization q))) →
    (∏ p ∈ R, p) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2.H3 := by
  rintro h1 ⟨B, hB⟩
  refine ⟨max B 87360, fun n hn => ?_⟩
  intro S R hS h3 hR he2 hrad hq2 hSbd
  rcases Nat.lt_or_ge n.primeFactors.card 6 with hc | hc
  · have h87 : n = 87360 := h1 n hn hS (by omega)
    have hdvd : (∏ p ∈ R, p) ∣ n :=
      (Finset.prod_dvd_prod_of_subset R n.primeFactors (fun p => p) (Finset.filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd n)
    have hle : (∏ p ∈ R, p) ≤ 87360 := by
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    exact le_trans hle (le_max_right _ _)
  · exact le_trans (hB n hn hc hS h3 hR he2 hrad hq2 hSbd) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R2_H3_R1
