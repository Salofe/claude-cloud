import OMAStatements.S_mo_218026
import Mathlib

open CategoryTheory

namespace OMA.Helpers

universe u

/-- The indiscrete category: exactly one morphism between any two objects. -/
def mo218026_indisc (α : Type u) : SmallCategory α where
  Hom _ _ := PUnit.{u+1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

/-- Any functor into a one-object indiscrete category is a groupoidal cartesian fibration. -/
theorem mo218026_gcf_to_point {C₁ C₂ : Type u} [Subsingleton C₂] :
    letI := mo218026_indisc C₁
    letI := mo218026_indisc C₂
    ∀ r : C₁ ⥤ C₂, OMA.S_mo_218026.GCF r := by
  let _ := mo218026_indisc C₁
  let _ := mo218026_indisc C₂
  intro r X _ e b α
  have h : e ⋙ r = b := CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) (fun _ _ _ => rfl)
  refine ⟨e, h, 𝟙 e, rfl, fun t k ψ _ => ⟨NatIso.ofComponents
    (fun x => { hom := PUnit.unit, inv := PUnit.unit, hom_inv_id := rfl, inv_hom_id := rfl })
    (fun _ => rfl), rfl, rfl⟩⟩

end OMA.Helpers

open OMA.Helpers in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218026.main) := by
  intro hmain
  letI cD := mo218026_indisc (ULift Unit)
  letI cE := mo218026_indisc (ULift Bool)
  let q : ULift Unit ⥤ ULift Bool :=
    { obj := fun _ => ULift.up false, map := fun _ => PUnit.unit }
  let p : ULift Bool ⥤ ULift Unit :=
    { obj := fun _ => ULift.up (), map := fun _ => PUnit.unit }
  have hq := hmain (ULift Unit) (ULift Bool) (ULift Unit) q p
    (mo218026_gcf_to_point p) (mo218026_gcf_to_point (q ⋙ p))
  let e : ULift Unit ⥤ ULift Unit := 𝟭 _
  let b : ULift Unit ⥤ ULift Bool :=
    { obj := fun _ => ULift.up true, map := fun _ => PUnit.unit }
  let α : b ⟶ e ⋙ q := { app := fun _ => PUnit.unit }
  obtain ⟨s, h, _⟩ := hq (ULift Unit) e b α
  have := congrArg (fun F : ULift Unit ⥤ ULift Bool => (F.obj (ULift.up ())).down) h
  simp [q, b] at this
