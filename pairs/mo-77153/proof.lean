import OMAStatements.S_mo_77153
import Mathlib

namespace OMA.Helpers.ZModFourHensel

instance factFour : Fact (1 < 4) := ⟨by norm_num⟩

theorem unit_or (a : ZMod 4) : IsUnit a ∨ IsUnit (1 - a) := by
  fin_cases a
  · exact Or.inr (IsUnit.of_mul_eq_one 1 (by decide))
  · exact Or.inl (IsUnit.of_mul_eq_one 1 (by decide))
  · exact Or.inr (IsUnit.of_mul_eq_one 3 (by decide))
  · exact Or.inl (IsUnit.of_mul_eq_one 3 (by decide))

theorem nonunit_sq (x : ZMod 4) (hx : ¬ IsUnit x) : x ^ 2 = 0 := by
  fin_cases x
  · decide
  · exact absurd (IsUnit.of_mul_eq_one 1 (by decide)) hx
  · decide
  · exact absurd (IsUnit.of_mul_eq_one 3 (by decide)) hx

instance localFour : IsLocalRing (ZMod 4) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self unit_or

instance henselFour : HenselianLocalRing (ZMod 4) where
  is_henselian := by
    intro f _ a₀ h₁ h₂
    obtain ⟨u, hu⟩ := h₂
    refine ⟨a₀ + -(f.eval a₀ * ↑u⁻¹), ?_, ?_⟩
    · have hsq : (-(f.eval a₀ * ↑u⁻¹)) ^ 2 = 0 := by
        have h0 : (f.eval a₀) ^ 2 = 0 :=
          nonunit_sq _ ((IsLocalRing.mem_maximalIdeal _).mp h₁)
        rw [neg_sq, mul_pow, h0, zero_mul]
      rw [Polynomial.IsRoot, Polynomial.eval_add_of_sq_eq_zero _ _ _ hsq, ← hu]
      have : (u : ZMod 4) * ↑u⁻¹ = 1 := Units.mul_inv u
      linear_combination (-(Polynomial.eval a₀ f)) * this
    · rw [add_sub_cancel_left]
      exact neg_mem (Ideal.mul_mem_right _ _ h₁)

end OMA.Helpers.ZModFourHensel

open OMA.Helpers.ZModFourHensel in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_77153.main) := by
  intro h
  obtain ⟨s, hs⟩ := h (ZMod 4) (ZMod 4)
  have h2 : (2 : ZMod 4) ∈ nilradical (ZMod 4) := mem_nilradical.mpr ⟨2, by decide⟩
  have hq : (1 + 1 : ZMod 4 ⧸ nilradical (ZMod 4)) = 0 := by
    rw [← map_one (Ideal.Quotient.mk (nilradical (ZMod 4))), ← map_add,
      Ideal.Quotient.eq_zero_iff_mem]
    exact h2
  have := congrArg s hq
  rw [map_add, map_one, map_zero] at this
  exact absurd this (by decide)
