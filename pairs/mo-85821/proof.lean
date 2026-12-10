import OMAStatements.S_mo_85821
import Mathlib

namespace OMA.Helpers.Mo85821
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_85821

theorem epi_of_retraction {C : Type*} [Category C] {A B : C} (r : B ⟶ A) (f : A ⟶ B)
    (h : f ≫ r = 𝟙 A) : Epi r :=
  have : IsSplitEpi r := ⟨⟨⟨f, h⟩⟩⟩
  inferInstance

end OMA.Helpers.Mo85821

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_85821 OMA.Helpers.Mo85821 in
theorem OMA.solution : type_of% @OMA.S_mo_85821.main := by
  intro X S hS hgen hsum hlift
  obtain ⟨n, j, p, hjp⟩ := hsum
  choose l hl using hlift
  let L : (∐ fun _ : Fin n => structureModule X) ⟶ S.X₂ :=
    Sigma.desc fun i => l (Sigma.ι (fun _ : Fin n => structureModule X) i ≫ p)
  have hL : L ≫ S.g = p := by
    apply Sigma.hom_ext
    intro i
    simp only [L, Sigma.ι_desc_assoc, hl]
  have hsec : (j ≫ L) ≫ S.g = 𝟙 S.X₃ := by rw [Category.assoc, hL, hjp]
  let sp := ShortComplex.Splitting.ofExactOfSection S hS.exact (j ≫ L) hsec hS.mono_f
  obtain ⟨I, q, hq⟩ := hgen
  refine ⟨I, q ≫ sp.r, ?_⟩
  have := epi_of_retraction sp.r S.f sp.f_r
  exact epi_comp q sp.r
