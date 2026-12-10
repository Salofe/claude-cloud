import OMAStatements.S_mo_237409
import Mathlib

/-!
Proof for mo-237409. The hemi-semidirect action is self-distributive because the rack
map sends x acting on y to conjugation, and it is invertible coordinatewise. In the
semidirect product, conjugation by the section of the right component is computed
directly; it agrees with conjugation by x for all x and y exactly when every element of
the kernel commutes with everything, using x = inl(left) * inr(right).
-/

namespace OMA.Helpers
open OMA.S_mo_237409 Rack
open scoped Quandles

def rack237409 {R X : Type*} [Rack R] (a : R →◃ Quandle.Conj (Equiv.Perm X)) : Rack (X × R) where
  act := hemiAct a
  self_distrib := by
    intro x y z
    simp only [hemiAct, Prod.mk.injEq]
    refine ⟨?_, self_distrib⟩
    rw [ShelfHom.map_act]
    change (a x.2) ((a y.2) z.1) = (a x.2 * a y.2 * (a x.2)⁻¹) ((a x.2) z.1)
    simp [Equiv.Perm.mul_apply]
  invAct x y := ((a x.2).symm y.1, x.2 ◃⁻¹ y.2)
  left_inv x y := by
    simp only [hemiAct, Equiv.symm_apply_apply, Rack.invAct_act_eq]
  right_inv x y := by
    simp only [hemiAct, Equiv.apply_symm_apply, Rack.act_invAct_eq]

end OMA.Helpers

open OMA.Helpers OMA.S_mo_237409 in
theorem OMA.solution : type_of% @OMA.S_mo_237409.main := by
  refine ⟨fun R X _ a => ⟨rack237409 a, fun x y => rfl⟩, fun N G _ _ φ => ?_⟩
  have h2 : ∀ x y : N ⋊[φ] G,
      SemidirectProduct.inr x.right * y * (SemidirectProduct.inr x.right)⁻¹ =
        groupHemiAct φ x y := by
    intro x y
    ext <;> simp [groupHemiAct]
  refine ⟨h2, ⟨fun h n y => ?_, fun h x y => ?_⟩⟩
  · have := h (SemidirectProduct.inl n) y
    rw [← h2] at this
    simp only [SemidirectProduct.right_inl, map_one, one_mul, inv_one, mul_one] at this
    exact (mul_inv_eq_iff_eq_mul.mp this)
  · rw [← h2]
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right x]
    rw [mul_inv_rev, mul_assoc, mul_assoc, mul_assoc]
    rw [← mul_assoc (SemidirectProduct.inr x.right), ← mul_assoc _ _ (SemidirectProduct.inr x.right)⁻¹]
    rw [(h x.left _).eq]
    group
