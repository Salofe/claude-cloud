import OMAStatements.S_mo_271096
import Mathlib

namespace OMA.Helpers.LocalicReflection271096

open CategoryTheory Opposite OMA.S_mo_271096

universe u v
variable {C : Type u} [Category.{v, u} C] (J : GrothendieckTopology C)

instance subsing (F : Subfunctor (OneP C)) (U : Cᵒᵖ) : Subsingleton (F.toFunctor.obj U) :=
  ⟨fun a b => Subtype.ext (Subsingleton.elim (α := PUnit) _ _)⟩

def phiF (I : Ideals J) : Subfunctor (OneP C) where
  obj U := fun _x => U.unop ∈ I.1
  map {U V} i := by
    intro a ha
    exact I.2.1 i.unop ha

theorem phi_sheaf (I : Ideals J) : Presieve.IsSheaf J (phiF J I).toFunctor := by
  intro X S hS x _
  have hX : X ∈ I.1 := I.2.2 X S hS (fun f hf => (x f hf).2)
  refine ⟨(⟨PUnit.unit, hX⟩ : (phiF J I).obj (op X)), fun Y f hf => Subsingleton.elim _ _, fun t _ => Subsingleton.elim _ _⟩

def phi (I : Ideals J) : SubOne J := ⟨phiF J I, phi_sheaf J I⟩

def psiSet (F : SubOne J) : Set C := {X | (F.1.obj (op X)).Nonempty}

theorem psi_prop (F : SubOne J) :
    (∀ {X Y : C}, (Y ⟶ X) → X ∈ psiSet J F → Y ∈ psiSet J F) ∧
    ∀ (X : C) (S : Sieve X), S ∈ J X → (∀ {Y} (f : Y ⟶ X), S f → Y ∈ psiSet J F) →
      X ∈ psiSet J F := by
  constructor
  · intro X Y g ⟨a, ha⟩
    exact ⟨_, F.1.map g.op ha⟩
  · intro X S hS hcov
    have mem : ∀ {Y} (f : Y ⟶ X), S f → PUnit.unit ∈ F.1.obj (op Y) := by
      intro Y f hf
      obtain ⟨a, ha⟩ := hcov f hf
      exact (Subsingleton.elim (α := PUnit) a PUnit.unit) ▸ ha
    let x : Presieve.FamilyOfElements F.1.toFunctor (S : Presieve X) :=
      fun Y f hf => ⟨PUnit.unit, mem f hf⟩
    have hc : x.Compatible := by
      intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ _
      exact Subsingleton.elim _ _
    obtain ⟨t, -, -⟩ := F.2 S hS x hc
    exact ⟨t.1, t.2⟩

def psi (F : SubOne J) : Ideals J := ⟨psiSet J F, psi_prop J F⟩

theorem psi_phi (I : Ideals J) : psi J (phi J I) = I := by
  apply Subtype.ext
  ext X
  simp only [psi, psiSet, phi, phiF]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨PUnit.unit, h⟩

theorem phi_psi (F : SubOne J) : phi J (psi J F) = F := by
  apply Subtype.ext
  apply Subfunctor.ext
  funext U
  ext a
  simp only [phi, phiF, psi, psiSet]
  constructor
  · rintro ⟨b, hb⟩; exact (Subsingleton.elim (α := PUnit) b a) ▸ hb
  · intro h; exact ⟨a, h⟩

end OMA.Helpers.LocalicReflection271096

open CategoryTheory OMA.Helpers.LocalicReflection271096 in
theorem OMA.solution : type_of% @OMA.S_mo_271096.main := by
  intro C _ J
  refine ⟨⟨⟨phi J, psi J, psi_phi J, phi_psi J⟩, ?_⟩⟩
  intro I I'
  simp only [Equiv.coe_fn_mk]
  change (phiF J I) ≤ (phiF J I') ↔ I.1 ≤ I'.1
  rw [Subfunctor.le_def]
  constructor
  · intro h X hX
    exact h (Opposite.op X) (show PUnit.unit ∈ (phiF J I).obj (Opposite.op X) from hX)
  · intro h U a ha
    exact h ha
