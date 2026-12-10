import OMAStatements.S_mo_85821
import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_85821.main := by
  intro X S hS hgen ⟨n, j, p, hjp⟩ hlift
  choose l hl using hlift
  let L : (∐ fun _ : Fin n => OMA.S_mo_85821.structureModule X) ⟶ S.X₂ :=
    Sigma.desc fun i => l (Sigma.ι (fun _ : Fin n => OMA.S_mo_85821.structureModule X) i ≫ p)
  have hL : L ≫ S.g = p := by
    apply Sigma.hom_ext
    intro i
    simp [L, hl]
  have hsec : (j ≫ L) ≫ S.g = 𝟙 S.X₃ := by
    rw [Category.assoc, hL, hjp]
  have hmono : Mono S.f := hS.mono_f
  let sp := ShortComplex.Splitting.ofExactOfSection S hS.exact (j ≫ L) hsec hmono
  obtain ⟨I, q, hq⟩ := hgen
  haveI : Epi sp.r := ⟨fun {Z} a b h => by
    have := congrArg (fun φ => S.f ≫ φ) h
    simpa [← Category.assoc, sp.f_r] using this⟩
  exact ⟨I, q ≫ sp.r, epi_comp q sp.r⟩
