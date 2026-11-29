import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R1
import Mathlib

/-!
# Two-adic count for unitary perfect numbers

`2 * n` is the product of `1 + p ^ e` over the prime powers `p ^ e` exactly dividing `n`.
Taking two-adic valuations, the factor `1 + 2 ^ a` is odd, and for odd `p` the valuation of
`1 + p ^ e` is `1` (even `e`) or `v_2(p + 1)` (odd `e`). Each summand is at least `1`.
-/

namespace OMA.Helpers

/-- For odd `p`, `1 + p ^ (2 k)` is `2 mod 4`. -/
theorem e1052h3_two_adic_even {p k : ℕ} (hp : Odd p) :
    (1 + p ^ (2 * k)).factorization 2 = 1 := by
  obtain ⟨s, hs⟩ : Odd (p ^ k) := hp.pow
  have hx : 1 + p ^ (2 * k) = 4 * (s * s + s) + 2 := by
    rw [pow_mul', hs]; ring
  have hne : 1 + p ^ (2 * k) ≠ 0 := by omega
  have h1 : 2 ^ 1 ∣ 1 + p ^ (2 * k) := ⟨2 * (s * s + s) + 1, by rw [hx]; ring⟩
  have h2 : ¬ 2 ^ 2 ∣ 1 + p ^ (2 * k) := by
    rw [hx]
    generalize s * s + s = u
    omega
  rw [Nat.prime_two.pow_dvd_iff_le_factorization hne] at h1 h2
  omega

/-- For odd `p`, `1 + p ^ (2 k + 1)` is `p + 1` times an odd number. -/
theorem e1052h3_two_adic_odd {p k : ℕ} (hp : Odd p) :
    (1 + p ^ (2 * k + 1)).factorization 2 = (p + 1).factorization 2 := by
  obtain ⟨t, ht⟩ := hp
  have hsq : p ^ 2 ≡ 1 [MOD 2 * (p + 1)] := by
    refine ((Nat.modEq_iff_dvd' (Nat.one_le_pow 2 p (by omega))).mpr ?_).symm
    refine ⟨t, ?_⟩
    have : p ^ 2 = 2 * (p + 1) * t + 1 := by subst ht; ring
    omega
  have hpow : p ^ (2 * k + 1) ≡ p [MOD 2 * (p + 1)] := by
    have := (hsq.pow k).mul_right p
    rw [one_pow, one_mul, ← pow_mul] at this
    rwa [pow_succ]
  have hmod : (1 + p ^ (2 * k + 1)) % (2 * (p + 1)) = p + 1 := by
    have h := (hpow.add_left 1)
    unfold Nat.ModEq at h
    rw [h, add_comm, Nat.mod_eq_of_lt (by omega)]
  set Q := (1 + p ^ (2 * k + 1)) / (2 * (p + 1))
  have hdecomp : 1 + p ^ (2 * k + 1) = (p + 1) * (2 * Q + 1) := by
    have := Nat.div_add_mod (1 + p ^ (2 * k + 1)) (2 * (p + 1))
    rw [hmod] at this
    rw [← this]; ring
  rw [hdecomp, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 2 * Q + 1 by omega), add_zero]

/-- Two-adic valuation of `1 + p ^ e` for odd `p`. -/
theorem e1052h3_two_adic {p e : ℕ} (hp : Odd p) :
    (1 + p ^ e).factorization 2 = if e % 2 = 0 then 1 else (p + 1).factorization 2 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' e
  · rw [if_pos (by omega)]; exact e1052h3_two_adic_even hp
  · rw [if_neg (by omega)]; exact e1052h3_two_adic_odd hp

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R1.H1 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  have hfac := congrArg (fun m => m.factorization 2) hsum
  rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hfac
  have hrest : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    by_cases h2 : 2 ∈ n.primeFactors
    · rw [← Finset.add_sum_erase _ _ h2]
      have ha : 1 ≤ n.factorization 2 := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff] at h2
        omega
      have hd : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
      rw [Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 1 + 2 ^ n.factorization 2 by omega),
        zero_add]
    · rw [Finset.erase_eq_of_notMem h2]
  have hterm : ∀ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      (if n.factorization p % 2 = 0 then 1 else (p + 1).factorization 2) := by
    intro p hp
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hp
    exact OMA.Helpers.e1052h3_two_adic ((Nat.prime_of_mem_primeFactors hm).odd_of_ne_two hne)
  rw [hrest, Finset.sum_congr rfl hterm] at hfac
  have heq : n.factorization 2 + 1 = ∑ p ∈ n.primeFactors.erase 2,
      (if n.factorization p % 2 = 0 then 1 else (p + 1).factorization 2) := by omega
  refine ⟨heq, ?_⟩
  rw [heq, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun p hp => ?_
  obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hp
  have hodd := (Nat.prime_of_mem_primeFactors hm).odd_of_ne_two hne
  split_ifs
  · exact le_rfl
  · have hd : 2 ^ 1 ∣ p + 1 := by obtain ⟨t, ht⟩ := hodd; exact ⟨t + 1, by omega⟩
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd
