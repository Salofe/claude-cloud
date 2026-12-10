import OMAStatements.S_mo_337098
import Mathlib

/-!
Proof for mo-337098. With a left calculus of fractions every morphism of the localized
category is a left fraction L(f) followed by the inverse of L(s) with s in W. For an
isomorphism, L(f) is then an isomorphism, so f lies in W by saturation; the converse
composes the inverted images. The right calculus case is dual.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_337098.main := by
  intro C D _ _ L W _ hsat X Y
  constructor
  · intro _
    constructor
    · rintro ⟨e⟩
      obtain ⟨φ, hφ⟩ := Localization.exists_leftFraction L W e.hom
      refine ⟨φ.Y', φ.f, φ.s, ?_, φ.hs⟩
      apply hsat
      have h : L.map φ.f = e.hom ≫ L.map φ.s := by
        rw [hφ, MorphismProperty.LeftFraction.map_comp_map_s]
      have : IsIso (L.map φ.s) := Localization.inverts L W _ φ.hs
      rw [h]
      infer_instance
    · rintro ⟨Z, f, g, hf, hg⟩
      have : IsIso (L.map f) := Localization.inverts L W _ hf
      have : IsIso (L.map g) := Localization.inverts L W _ hg
      exact ⟨asIso (L.map f) ≪≫ (asIso (L.map g)).symm⟩
  · intro _
    constructor
    · rintro ⟨e⟩
      obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction L W e.hom
      refine ⟨φ.X', φ.s, φ.f, φ.hs, ?_⟩
      apply hsat
      have h : L.map φ.f = L.map φ.s ≫ e.hom := by
        rw [hφ, MorphismProperty.RightFraction.map_s_comp_map]
      have : IsIso (L.map φ.s) := Localization.inverts L W _ φ.hs
      rw [h]
      infer_instance
    · rintro ⟨Z, f, g, hf, hg⟩
      have : IsIso (L.map f) := Localization.inverts L W _ hf
      have : IsIso (L.map g) := Localization.inverts L W _ hg
      exact ⟨(asIso (L.map f)).symm ≪≫ asIso (L.map g)⟩
