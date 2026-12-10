import OMAStatements.S_mo_379974

open CategoryTheory MonoidalCategory OMA.S_mo_379974

namespace OMA.Helpers

universe v u

def isoMon379974 (C : Type u) [Category.{v} C] [MonoidalCategory C] : Monoid (Classes C) where
  mul := Quotient.map₂ (fun A B => A ⊗ B) (fun _ _ h _ _ k => by
    obtain ⟨i⟩ := h; obtain ⟨j⟩ := k; exact ⟨tensorIso i j⟩)
  one := cls (𝟙_ C)
  mul_assoc a b c := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    induction c using Quotient.ind
    exact Quotient.sound ⟨α_ _ _ _⟩
  one_mul a := by
    induction a using Quotient.ind
    exact Quotient.sound ⟨λ_ _⟩
  mul_one a := by
    induction a using Quotient.ind
    exact Quotient.sound ⟨ρ_ _⟩

theorem isoMon379974_mul {C : Type u} [Category.{v} C] [MonoidalCategory C] (A B : C) :
    @HMul.hMul _ _ _ (@instHMul _ (isoMon379974 C).toMulOneClass.toMul) (cls A) (cls B) =
      cls (A ⊗ B) := rfl

theorem isoMon379974_isUnit {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C) :
    @IsUnit _ (isoMon379974 C) (cls X) ↔ TensorUnitLike X := by
  letI := isoMon379974 C
  rw [isUnit_iff_exists]
  constructor
  · rintro ⟨b, h1, h2⟩
    induction b using Quotient.ind with
    | _ Y =>
      refine ⟨Y, ?_, ?_⟩
      · exact Quotient.exact (h1 : cls (X ⊗ Y) = cls (𝟙_ C))
      · exact Quotient.exact (h2 : cls (Y ⊗ X) = cls (𝟙_ C))
  · rintro ⟨Y, h1, h2⟩
    exact ⟨cls Y, Quotient.sound h1, Quotient.sound h2⟩

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_379974.main := by
  intro C _ _
  letI := OMA.Helpers.isoMon379974 C
  refine ⟨OMA.Helpers.isoMon379974 C, rfl, fun A B => rfl, ?_⟩
  intro X
  rw [irreducible_iff, OMA.Helpers.isoMon379974_isUnit]
  unfold TensorIrreducible
  apply and_congr Iff.rfl
  constructor
  · intro h a b hab
    induction a using Quotient.ind with
    | _ A =>
    induction b using Quotient.ind with
    | _ B =>
    change IsUnit (cls A) ∨ IsUnit (cls B)
    rw [OMA.Helpers.isoMon379974_isUnit, OMA.Helpers.isoMon379974_isUnit]
    exact h A B (Quotient.exact (hab : cls X = cls (A ⊗ B)))
  · intro h A B hAB
    rw [← OMA.Helpers.isoMon379974_isUnit, ← OMA.Helpers.isoMon379974_isUnit]
    exact h (Quotient.sound hAB : cls X = cls A * cls B)
