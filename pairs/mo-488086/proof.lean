import OMAStatements.S_mo_488086
import Mathlib

namespace OMA.Helpers

open OMA.S_mo_488086

theorem mo488086_U (m n : ℕ) (F : PowerSeries ℂ) :
    PowerSeries.coeff n (U m F) = ((m : ℂ)⁻¹ * ∑ v ∈ Finset.range 4,
      Complex.exp (2 * Real.pi * Complex.I * (v : ℂ) * (n : ℂ) / (m : ℂ))) *
        PowerSeries.coeff n F := by
  unfold OMA.S_mo_488086.U OMA.S_mo_488086.translate
  rw [map_smul, map_sum, smul_eq_mul]
  simp only [PowerSeries.coeff_mk]
  conv_rhs => rw [mul_assoc, Finset.sum_mul]

theorem mo488086_bracket (k l r n : ℕ) (f g : PowerSeries ℂ) :
    PowerSeries.coeff n (bracket k l r f g) =
      ∑ j ∈ Finset.range (r + 1), weight k l r j *
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          ((p.1 : ℂ) ^ j * PowerSeries.coeff p.1 f) *
            ((p.2 : ℂ) ^ (r - j) * PowerSeries.coeff p.2 g) := by
  unfold bracket
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul, PowerSeries.coeff_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  unfold Dpow
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_488086.main := by
  intro k l r m _ _ _ f g n
  rw [mo488086_U, mo488086_bracket]
