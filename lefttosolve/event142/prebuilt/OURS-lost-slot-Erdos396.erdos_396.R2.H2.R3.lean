import OMAReductions.R_Erdos396_erdos_396_R2

-- Reduction Erdos396.erdos_396.R2.H2.R3 of Erdos396.erdos_396.R2.H2
-- Credit: @Salofe

/-!
# Erdős 396, square sieve step: large primes read off the cofactor

By Kummer's theorem a prime `p` divides `C(2n, n)` exactly when adding `n` to itself in base `p`
produces at least one carry, i.e. when some `j ≥ 1` has `p ^ j ≤ 2 * (n % p ^ j)`.

Let `p > 2k` be a prime dividing `n - i` with `i ≤ k`. Then the last base-`p` digit of `n` is
`i < p / 2`, which carries nothing, and the higher digits of `n` are the digits of the cofactor
`(n - i) / p`, with no incoming carry. So `p ∣ C(2n, n)` becomes a digit condition on the
cofactor alone.

* `H1` (a lemma on base-`p` digits): for a prime `p`, `2 i < p`, `i ≤ n` and `p ∣ n - i`,
  `p ∣ C(2n, n)` iff some `j ≥ 1` has `p ^ j ≤ 2 * (((n - i) / p) % p ^ j)`.
* `H2` (the open core, an equivalent form): the step, with the condition at the primes
  `p > 2k` stated on the cofactor `(n - i) / p` of each factor `n - i` that `p` divides. Given
  `H1` the two are equivalent. Whether such sets `G` exist for every `k` is open: it is the
  arithmetic core of Erdős 396.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3

/-- Kummer's criterion at a prime dividing `n - i` with a small last digit `i`. -/
def H1 : Prop :=
  ∀ p i n : ℕ, p.Prime → 2 * i < p → i ≤ n → p ∣ n - i →
    (p ∣ n.centralBinom ↔ ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((n - i) / p) % p ^ j))

/-- The step with the condition at the primes `p > 2k` stated on the cofactor. -/
def H2 : Prop := ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.range T ∧
      (k+1) * (T / B + Nat.sqrt (M*T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p →
        let n := M * (t+1) - 1
        (p ≤ 2 * k → p ∣ n.descFactorial (k+1) → p ∣ n.centralBinom) ∧
        (2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((n - i) / p) % p ^ j))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, hM⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hkM hMs => ?_⟩
  obtain ⟨T, G, hGT, hcard, hG⟩ := hM M hkM hMs
  refine ⟨T, G, hGT, hcard, fun t ht p hp hBp => ?_⟩
  have hc := hG t ht p hp hBp
  simp only at hc ⊢
  obtain ⟨hsmall, hlarge⟩ := hc
  intro hd
  rcases le_or_gt p (2 * k) with hpk | hpk
  · exact hsmall hpk hd
  · have hMt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    rw [Nat.descFactorial_eq_prod_range] at hd
    obtain ⟨i, hi, hdi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (h1 p i (M * (t + 1) - 1) hp (by omega) (by omega) hdi).mpr
      (hlarge hpk i hik hdi)

end OMA.R_Erdos396_erdos_396_R2_H2_R3
