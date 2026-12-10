import OMAStatements.S_mo_333751
import Mathlib

namespace OMA.Helpers

universe u v w

theorem mo333751_main (k : Type u) [Field k] (G : Type v) [LieRing G] [LieAlgebra k G]
    (V : Type w) [AddCommGroup V] [Module k V] [LieRingModule G V] [LieModule k G V] :
    (∃ e : (V →ₗ⁅k,G⁆ G) ≃ OMA.S_mo_333751.Lift k G V,
      ∀ f (x : G) (m : V), (e f).val (x,m) = f m) ∧
    (∀ x y z : G, ⁅x,⁅y,z⁆⁆ = ⁅⁅x,y⁆,z⁆ + ⁅y,⁅x,z⁆⁆) := by
  let toL : (V →ₗ⁅k,G⁆ G) → OMA.S_mo_333751.Lift k G V := fun f =>
    ⟨(f : V →ₗ[k] G).comp (LinearMap.snd k G V), by intro x; simp, by
      intro x y m n
      simp [map_sub, LieModuleHom.map_lie]⟩
  let ofL : OMA.S_mo_333751.Lift k G V → (V →ₗ⁅k,G⁆ G) := fun d =>
    { toLinearMap := d.val.comp (LinearMap.inr k G V),
      map_lie' := by
        intro x n
        have h := d.2.2 x 0 0 n
        have h0 := d.2.1 x
        simp only [lie_zero, zero_lie, sub_zero] at h
        simpa [h0] using h }
  refine ⟨⟨⟨toL, ofL, ?_, ?_⟩, fun f x m => rfl⟩, fun x y z => leibniz_lie x y z⟩
  · intro f
    ext m
    simp [toL, ofL]
  · intro d
    apply Subtype.ext
    apply LinearMap.ext
    rintro ⟨x, m⟩
    have h0 := d.2.1 x
    have hs : (x, m) = (x, (0 : V)) + ((0 : G), m) := by simp
    show d.val ((0 : G), m) = d.val (x, m)
    rw [hs, map_add, h0, zero_add]

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_333751.main := by
  intros
  exact mo333751_main _ _ _
