import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2
import Mathlib

-- Kummer: the p-adic valuation of C(2n, n) equals the number of base-p carries of n + n,
-- so the carry count is a lower bound (in fact an equality).

namespace OMA.Helpers

theorem e396r2_centralBinom_factorization_eq_carries (p n : ℕ) (hp : p.Prime) :
    (Nat.centralBinom n).factorization p =
      ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  have hK := Nat.factorization_choose' (n := n) (k := n) (b := Nat.log p (2 * n) + 1) hp
    (by rw [two_mul]; omega)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hK, ← two_mul]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, by omega⟩, by omega⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, by omega⟩, by omega⟩

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2.H1 := by
  intro p n hp
  exact (OMA.Helpers.e396r2_centralBinom_factorization_eq_carries p n hp).ge
