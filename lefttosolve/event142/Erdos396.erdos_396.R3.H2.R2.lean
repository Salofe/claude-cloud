import OMAReductions.R_Erdos396_erdos_396_R3

-- Reduction Erdos396.erdos_396.R3.H2.R2 of Erdos396.erdos_396.R3.H2
-- Credit: @Salofe

/-!
# Erdős 396, carry form: large primes factor by factor

The step asks that for every `k` some `n > k` satisfies the carry inequality at every prime `p`:
the total `p`-adic valuation of `n, n - 1, …, n - k` is at most the number of carries when `n` is
added to itself in base `p` (the number of `j ≥ 1` with `p ^ j ≤ 2 * (n % p ^ j)`).

For a prime `p > 2k` the inequality can be moved from `n` to a single factor. Such a prime
divides at most one of the numbers `n - i` (two of them differ by less than `p`). If
`n - i = p ^ v * m` with `v ≥ 1` and `p ∤ m`, then `n = p ^ v * m + i` with `2 i < p`: the last
base-`p` digit of `n` is `i`, the next `v - 1` digits are `0`, none of these positions carries,
and the digits above are those of `m` with no incoming carry. So `n` and `m` have the same number
of carries.

* `H1` (a lemma on base-`p` digits): if `2 i < p` and `v ≥ 1`, then `p ^ v * m + i` and `m`
  have the same number of carries when doubled in base `p`.
* `H2` (the open core, an equivalent form): for every `k` some `n > k` satisfies the carry
  inequality at the primes `p ≤ 2k`, and for every prime `p > 2k` and every `i ≤ k` the
  `p`-adic valuation `v` of `n - i` is at most the number of carries of `(n - i) / p ^ v`. In
  this form the condition at the large primes involves each factor `n - i` separately. With
  `H1` it is equivalent to the step; whether it holds for all `k` is open.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2

/-- Shifting by a power of `p` and adding a small last digit does not change the carries. -/
def H1 : Prop :=
  ∀ p i v m : ℕ, p.Prime → 2 * i < p → 0 < v →
    ((Finset.Ico 1 (2 * (p ^ v * m + i) + 1)).filter
        fun j => p ^ j ≤ 2 * ((p ^ v * m + i) % p ^ j)).card =
      ((Finset.Ico 1 (2 * m + 1)).filter fun j => p ^ j ≤ 2 * (m % p ^ j)).card

/-- The core with the condition at the primes `p > 2k` stated factor by factor. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ 2 * k →
      ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k →
      padicValNat p (n - i) ≤
        ((Finset.Ico 1 (2 * ((n - i) / p ^ padicValNat p (n - i)) + 1)).filter
          fun j => p ^ j ≤ 2 * (((n - i) / p ^ padicValNat p (n - i)) % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3.H2 := by
  intro h1 h2 k
  obtain ⟨n, hkn, hs, hl⟩ := h2 k
  refine ⟨n, hkn, fun p hp => ?_⟩
  rcases le_or_gt p (2 * k) with hpk | hpk
  · exact hs p hp hpk
  · haveI := Fact.mk hp
    have hp1 : 1 < p := hp.one_lt
    by_cases hex : ∃ i ∈ Finset.range (k + 1), p ∣ n - i
    · obtain ⟨i0, hi0, hdvd⟩ := hex
      have hi0k : i0 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi0)
      have hsum : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) =
          padicValNat p (n - i0) := by
        apply Finset.sum_eq_single i0
        · intro i hi hne
          apply padicValNat.eq_zero_of_not_dvd
          intro hd
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          · have h3 : p ∣ (n - i) - (n - i0) := Nat.dvd_sub hd hdvd
            have h4 : (n - i) - (n - i0) = i0 - i := by omega
            rw [h4] at h3
            have := Nat.le_of_dvd (by omega) h3
            omega
          · have h3 : p ∣ (n - i0) - (n - i) := Nat.dvd_sub hdvd hd
            have h4 : (n - i0) - (n - i) = i - i0 := by omega
            rw [h4] at h3
            have := Nat.le_of_dvd (by omega) h3
            omega
        · intro h
          exact absurd hi0 h
      have hpv : p ^ padicValNat p (n - i0) ∣ n - i0 := pow_padicValNat_dvd
      have hv : 0 < padicValNat p (n - i0) :=
        one_le_padicValNat_of_dvd (by omega) hdvd
      have hm : p ^ padicValNat p (n - i0) * ((n - i0) / p ^ padicValNat p (n - i0)) =
          n - i0 := Nat.mul_div_cancel' hpv
      have hn : p ^ padicValNat p (n - i0) * ((n - i0) / p ^ padicValNat p (n - i0)) + i0 =
          n := by omega
      have hc := h1 p i0 (padicValNat p (n - i0)) ((n - i0) / p ^ padicValNat p (n - i0)) hp
        (by omega) hv
      rw [hn] at hc
      rw [hsum, hc]
      exact hl p hp hpk i0 hi0k
    · push Not at hex
      have hsum : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) = 0 :=
        Finset.sum_eq_zero fun i hi => padicValNat.eq_zero_of_not_dvd (hex i hi)
      rw [hsum]
      exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R2
