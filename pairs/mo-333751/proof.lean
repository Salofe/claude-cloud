import OMAStatements.S_mo_333751
import Mathlib

namespace OMA.Helpers.LieLiftCorrespondence

open OMA.S_mo_333751

variable (k : Type*) [Field k] (G : Type*) [LieRing G] [LieAlgebra k G]
variable (V : Type*) [AddCommGroup V] [Module k V] [LieRingModule G V] [LieModule k G V]

/-- The lift attached to a Lie module map: ignore the first coordinate. -/
def toLift (f : V →ₗ⁅k,G⁆ G) : Lift k G V :=
  ⟨(f : V →ₗ[k] G).comp (LinearMap.snd k G V), by
    refine ⟨fun x => by simp, fun x y m n => ?_⟩
    simp [LieModuleHom.map_lie]⟩

omit [LieModule k G V] in
theorem lift_eq (d : Lift k G V) (x : G) (m : V) : d.val (x, m) = d.val (0, m) := by
  have h : ((x, m) : G × V) = (x, 0) + (0, m) := by simp
  rw [h, map_add, d.property.1 x, zero_add]

/-- The Lie module map attached to a lift: restrict to the second coordinate. -/
def ofLift (d : Lift k G V) : V →ₗ⁅k,G⁆ G :=
  { toFun := fun m => d.val (0, m)
    map_add' := fun m n => by
      rw [← map_add]; simp
    map_smul' := fun c m => by
      rw [← map_smul]; simp
    map_lie' := fun {x} {m} => by
      have h := d.property.2 x 0 0 m
      simp only [lie_zero, zero_lie, sub_zero] at h
      simpa using h }

end OMA.Helpers.LieLiftCorrespondence

open OMA.Helpers.LieLiftCorrespondence in
theorem OMA.solution : type_of% @OMA.S_mo_333751.main := by
  intro k _ G _ _ V _ _ _ _
  refine ⟨⟨⟨toLift k G V, ofLift k G V, fun f => ?_, fun d => ?_⟩, fun f x m => rfl⟩,
    fun x y z => leibniz_lie x y z⟩
  · ext m; rfl
  · apply Subtype.ext
    apply LinearMap.ext
    rintro ⟨x, m⟩
    show d.val (0, m) = d.val (x, m)
    rw [lift_eq k G V d x m]
