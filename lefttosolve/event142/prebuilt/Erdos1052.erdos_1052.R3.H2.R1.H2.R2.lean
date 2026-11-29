import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1

-- Reduction Erdos1052.erdos_1052.R3.H2.R1.H2.R2 of Erdos1052.erdos_1052.R3.H2.R1.H2
-- Credit: @Salofe

/-!
# Erdős 1052, the exponent of 2: four and five prime factors classified, six or more open

The step asks for a bound `A` on the exponent of `2` in every unitary perfect number with at
least four distinct prime factors. Write the unitary prime-power parts of such a number as
`q_1, ..., q_k`; they are pairwise coprime prime powers at least `2` with
`∏ (1 + q_i) = 2 ∏ q_i`.

* `H1` (the classification of Subbarao and Warren, 1966, for four and five distinct prime
  factors): no unitary perfect number has exactly four distinct prime factors, and the only one
  with exactly five is `87360 = 2 ^ 6 * 3 * 5 * 7 * 13`. The underlying equation has 33 integer
  solutions with four sorted parts at least `2` and 674 with five; none of the first kind and
  only `(3, 5, 7, 13, 64)` of the second kind is pairwise coprime. Its exponent of `2` is `6`.
* `H2` (the open core): the same bounded-exponent statement for unitary perfect numbers with at
  least six distinct prime factors. It is a restriction of the step, so not stronger. The fifth
  known unitary perfect number has twelve distinct prime factors; whether there are infinitely
  many unitary perfect numbers is open, and so is this bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2

/-- No unitary perfect number has exactly four distinct prime factors, and the only one with
exactly five is `87360`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card → n.primeFactors.card ≤ 5 →
    n = 87360

/-- The open core: bounded exponent of 2 once there are at least six prime factors. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 6 ≤ n.primeFactors.card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨A, hA⟩ := h2
  refine ⟨max A 6, fun n hn hc => ?_⟩
  rcases Nat.lt_or_ge n.primeFactors.card 6 with h6 | h6
  · have hv : padicValNat 2 87360 = 6 := by
      rw [show (87360 : ℕ) = 2 ^ 6 * 1365 by norm_num,
        padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by norm_num)]
    rw [h1 n hn hc (by omega), hv]
    exact le_max_right _ _
  · exact le_trans (hA n hn h6) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2
