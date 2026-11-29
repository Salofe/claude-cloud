import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3
import Mathlib

-- Reduction Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R1 of Erdos396.erdos_396.R2.H2.R3.H2.R3.H2
-- Credit: @Salofe

/-!
# Erdős 396 sieve core: the primes above `√n` are classified exactly

The step asks, on a `B`-smooth progression `n = M * (t + 1) - 1`, for many endpoints at which
every prime `p > B` dividing some `n - i` (`i ≤ k`) gives a carry when `n` is doubled in base
`p`, i.e. `s_p(2 * n) < 2 * s_p(n)` for the base-`p` digit sum `s_p`. Such a prime satisfies
`n % p = i`, so `2 * (n % p) < p` because `B ≥ 2 * k + 2`.

For the primes with `n < p ^ 2` the answer is completely determined by the size of `p`
(the Erdős–Bertrand phenomenon for central binomial coefficients): writing `n = a * p + r` with
`a < p` and `2 * r < p`, the number `2 * n = 2 * a * p + 2 * r` acquires a third base-`p` digit
exactly when `2 * a ≥ p`, and this happens exactly when `p ^ 2 ≤ 2 * n`. So the primes in
`(√n, √(2n)]` always carry and the primes above `√(2n)` never carry.

* `H1` (two-digit classification): for a prime `p` with `2 * (n % p) < p` and `n < p ^ 2`,
  `s_p(2 * n) < 2 * s_p(n)` holds if and only if `p ^ 2 ≤ 2 * n`.
* `H2` (the remaining core, an equivalent form): the same sieve, where at each prime `p > B`
  dividing the window one asks for `p ^ 2 ≤ 2 * n` (the window is `√(2n)`-smooth above `B`)
  and for the digit-sum carry only when `p ^ 2 ≤ n`. With `H1` it is equivalent to the step;
  it is open (Erdős 396).
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1

open Finset

/-- Two-digit classification: above `√n` a prime carries exactly when `p ^ 2 ≤ 2 * n`. -/
def H1 : Prop :=
  ∀ n p : ℕ, p.Prime → 2 * (n % p) < p → n < p ^ 2 →
    ((Nat.digits p (2 * n)).sum < 2 * (Nat.digits p n).sum ↔ p ^ 2 ≤ 2 * n)

/-- The sieve with the primes above `√n` replaced by the smoothness bound `p ^ 2 ≤ 2 * n`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        p ^ 2 ≤ 2 * (M * (t + 1) - 1) ∧
          (p ^ 2 ≤ M * (t + 1) - 1 →
            (Nat.digits p (2 * (M * (t + 1) - 1))).sum <
              2 * (Nat.digits p (M * (t + 1) - 1)).sum)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3.H2 := by
  intro h1 h2 k
  obtain ⟨B, hkB, hBM⟩ := h2 k
  refine ⟨B, hkB, fun M hkM hsmooth => ?_⟩
  obtain ⟨T, G, hGT, hcard, hG⟩ := hBM M hkM hsmooth
  refine ⟨T, G, hGT, hcard, fun t ht p hp hBp i hik hdvd => ?_⟩
  obtain ⟨hsq, hlow⟩ := hG t ht p hp hBp i hik hdvd
  rcases le_or_gt (p ^ 2) (M * (t + 1) - 1) with hle | hgt
  · exact hlow hle
  · have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hin : i ≤ M * (t + 1) - 1 := by omega
    have hsplit : M * (t + 1) - 1 = (M * (t + 1) - 1 - i) + i := by omega
    have hz : (M * (t + 1) - 1 - i) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hrem : (M * (t + 1) - 1) % p = i := by
      rw [hsplit, Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    exact (h1 (M * (t + 1) - 1) p hp (by omega) hgt).mpr hsq

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1
