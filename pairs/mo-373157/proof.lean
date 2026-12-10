import OMAStatements.S_mo_373157
import Mathlib

/-!
Proof for mo-373157. Expanding the product of the three group-algebra sums gives a triple
sum of singles at r q r'. For fixed r and q the innermost sum over r' in R picks out the
single element r' = (r q)^(-1) g, which lies in R exactly when it is counted by rowCount.
-/

open OMA.S_mo_373157 in
theorem OMA.solution : type_of% @OMA.S_mo_373157.main := by
  classical
  intro n R C g
  unfold rowSum columnSum signedCount rowCount
  simp only [Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul, mul_one,
    MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have inner : ∀ r q : Equiv.Perm (Fin n),
      (∑ r' ∈ Finset.univ.filter (fun g => g ∈ R),
        if r * q * r' = g then (Equiv.Perm.sign q : ℤ) else 0) =
      if (r * q)⁻¹ * g ∈ R then (Equiv.Perm.sign q : ℤ) else 0 := by
    intro r q
    have : ∀ r', (r * q * r' = g) ↔ ((r * q)⁻¹ * g = r') := by
      intro r'; rw [inv_mul_eq_iff_eq_mul, eq_comm]
    simp only [this]
    rw [Finset.sum_ite_eq]
    simp
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [Finset.sum_comm]
  simp only [inner]
  rw [Finset.sum_filter, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  by_cases h1 : r ∈ R <;> by_cases h2 : (r * q)⁻¹ * g ∈ R <;> simp [h1, h2]
