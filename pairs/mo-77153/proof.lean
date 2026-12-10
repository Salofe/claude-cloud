import OMAStatements.S_mo_77153
import Mathlib

namespace OMA.Helpers

theorem mo77153_nonunit (z : ZMod 4) : ¬ IsUnit z ↔ z = 0 ∨ z = 2 := by
  have : Fact (1 < 4) := ⟨by norm_num⟩
  constructor
  · intro h
    fin_cases z
    · left; rfl
    · exact absurd (isUnit_iff_exists_inv.mpr ⟨(1 : ZMod 4), by decide⟩) h
    · right; rfl
    · exact absurd (isUnit_iff_exists_inv.mpr ⟨(3 : ZMod 4), by decide⟩) h
  · rintro (rfl | rfl) hu
    · exact not_isUnit_zero hu
    · obtain ⟨y, hy⟩ := hu.exists_right_inv
      fin_cases y <;> revert hy <;> decide

theorem mo77153_local : IsLocalRing (ZMod 4) := by
  have : Fact (1 < 4) := ⟨by norm_num⟩
  apply IsLocalRing.of_nonunits_add
  intro a b ha hb
  have ha' := (mo77153_nonunit a).mp ha
  have hb' := (mo77153_nonunit b).mp hb
  show ¬ IsUnit (a + b)
  rw [mo77153_nonunit]
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> decide

theorem mo77153_henselian : HenselianLocalRing (ZMod 4) := by
  let _ := mo77153_local
  refine { toIsLocalRing := mo77153_local, is_henselian := ?_ }
  intro f _ a₀ h₁ h₂
  set y : ZMod 4 := -(f.eval a₀) * ↑(h₂.unit⁻¹) with hy
  have hym : y ∈ IsLocalRing.maximalIdeal (ZMod 4) := by
    rw [hy]
    exact Ideal.mul_mem_right _ _ (neg_mem h₁)
  have hyy : y ^ 2 = 0 := by
    have : ¬ IsUnit y := (IsLocalRing.mem_maximalIdeal y).mp hym
    rcases (mo77153_nonunit y).mp this with h | h <;> rw [h] <;> decide
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion f a₀ y
  refine ⟨a₀ + y, ?_, by simpa using hym⟩
  rw [Polynomial.IsRoot, hk, hyy, mul_zero, add_zero, hy]
  have hu : f.derivative.eval a₀ * ↑(h₂.unit⁻¹) = 1 := h₂.mul_val_inv
  calc f.eval a₀ + f.derivative.eval a₀ * (-(f.eval a₀) * ↑(h₂.unit⁻¹))
      = f.eval a₀ - f.eval a₀ * (f.derivative.eval a₀ * ↑(h₂.unit⁻¹)) := by ring
    _ = 0 := by rw [hu, mul_one, sub_self]

end OMA.Helpers

open OMA.Helpers in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_77153.main) := by
  intro h
  let _ := mo77153_henselian
  obtain ⟨s, hs⟩ := h (ZMod 4) (ZMod 4)
  have h2 : (2 : ZMod 4) ∈ nilradical (ZMod 4) := mem_nilradical.mpr ⟨2, by decide⟩
  have e1 : Ideal.Quotient.mk (nilradical (ZMod 4)) 2 = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr h2
  have e2 := hs (Ideal.Quotient.mk (nilradical (ZMod 4)) 1)
  have e3 : s (Ideal.Quotient.mk (nilradical (ZMod 4)) 1) = 1 := by rw [map_one, map_one]
  have e4 : s (Ideal.Quotient.mk (nilradical (ZMod 4)) 2) = 2 := by
    have : (2 : ZMod 4) = 1 + 1 := by decide
    rw [this, map_add, map_add, e3]
  rw [e1, map_zero] at e4
  exact absurd e4 (by decide)
