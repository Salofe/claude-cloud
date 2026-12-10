import OMAStatements.S_mo_85821
import Mathlib

/-! The lifting hypothesis yields a section of S.g, so the sequence splits and S.X1 is a retract of the globally generated S.X2. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_85821.main := by
  intro X S hS hgen hsum hlift
  obtain ⟨n, j, p, hjp⟩ := hsum
  choose l hl using fun i : Fin n => hlift (Sigma.ι (fun _ : Fin n => OMA.S_mo_85821.structureModule X) i ≫ p)
  let L : (∐ fun _ : Fin n => OMA.S_mo_85821.structureModule X) ⟶ S.X₂ := Sigma.desc l
  have hL : L ≫ S.g = p := by
    apply Sigma.hom_ext; intro i
    simp [L, hl]
  have hsec : (j ≫ L) ≫ S.g = 𝟙 S.X₃ := by rw [Category.assoc, hL, hjp]
  have := hS.mono_f
  let sp := ShortComplex.Splitting.ofExactOfSection S hS.exact (j ≫ L) hsec hS.mono_f
  obtain ⟨I, q, hq⟩ := hgen
  refine ⟨I, q ≫ sp.r, ?_⟩
  have : IsSplitEpi sp.r := ⟨⟨S.f, sp.f_r⟩⟩
  exact epi_comp q sp.r
