import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R3.H1.R2.H3.R1.H1: the 2-adic balance of a unitary perfect number.
-- Credit: @Salofe

namespace OMA.Helpers

/-- For `a ≥ 1` the number `1 + 2 ^ a` is odd, so `2` does not occur in it. -/
theorem upn1052bal_two_part (a : ℕ) (ha : 1 ≤ a) : (1 + 2 ^ a).factorization 2 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  omega

/-- Comparing the exponent of `2` on both sides of `∏ (1 + p ^ e) = 2 n`. -/
theorem upn1052bal_balance : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R1.H1 := by
  intro n hn S R
  obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hs
  have hfac : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
      (2 * n).factorization 2 := by rw [hs]
  rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self,
    ← Finset.sum_filter_add_sum_filter_not n.primeFactors (fun p => p ≠ 2)] at hfac
  have hzero : ∑ p ∈ n.primeFactors with ¬ p ≠ 2,
      (1 + p ^ n.factorization p).factorization 2 = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_filter, not_not] at hp
    obtain ⟨hp, rfl⟩ := hp
    exact upn1052bal_two_part _
      (Nat.prime_two.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hp))
  rw [hzero, add_zero,
    ← Finset.sum_filter_add_sum_filter_not _ (fun p => n.factorization p = 1),
    Finset.filter_filter, Finset.filter_filter] at hfac
  have hS : ∑ p ∈ S, (1 + p).factorization 2 =
      ∑ p ∈ n.primeFactors with (p ≠ 2 ∧ n.factorization p = 1),
        (1 + p ^ n.factorization p).factorization 2 := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  rw [hS]
  exact (hfac.trans (add_comm _ _)).symm

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R2_H3_R1.H1 :=
  OMA.Helpers.upn1052bal_balance
