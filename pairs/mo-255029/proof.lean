import OMAStatements.S_mo_255029
import Mathlib

namespace OMA.Helpers.ExtensionOrbit

open CategoryTheory CategoryTheory.Limits OMA.S_mo_255029

theorem orbit_iff {D : Type*} [Category D] [HasZeroMorphisms D] {A B : D}
    (e f : Extension A B) :
    EndpointOrbit e f ↔ ∃ h : e.V ≅ f.V,
      e.i ≫ h.hom ≫ f.p = 0 ∧ f.i ≫ h.inv ≫ e.p = 0 := by
  constructor
  · rintro ⟨a, b, h, h1, h2⟩
    refine ⟨h, ?_, ?_⟩
    · rw [← Category.assoc, h1, Category.assoc, f.zero, comp_zero]
    · have hf : f.i = a.inv ≫ e.i ≫ h.hom := by
        rw [h1, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      rw [hf]
      simp [e.zero]
  · rintro ⟨h, h1, h2⟩
    haveI := e.mono_i
    haveI := f.mono_i
    haveI := e.epi_p
    haveI := f.epi_p
    obtain ⟨g1, hg1⟩ := f.lift (e.i ≫ h.hom) (by simpa using h1)
    obtain ⟨g2, hg2⟩ := e.lift (f.i ≫ h.inv) (by simpa using h2)
    obtain ⟨b1, hb1⟩ := e.desc (h.hom ≫ f.p) (by simpa using h1)
    obtain ⟨b2, hb2⟩ := f.desc (h.inv ≫ e.p) (by simpa using h2)
    have a12 : g1 ≫ g2 = 𝟙 A := by
      apply (cancel_mono e.i).mp
      rw [Category.assoc, hg2, ← Category.assoc, hg1]
      simp
    have a21 : g2 ≫ g1 = 𝟙 A := by
      apply (cancel_mono f.i).mp
      rw [Category.assoc, hg1, ← Category.assoc, hg2]
      simp
    have b12 : b1 ≫ b2 = 𝟙 B := by
      apply (cancel_epi e.p).mp
      rw [← Category.assoc, hb1, Category.assoc, hb2]
      simp
    have b21 : b2 ≫ b1 = 𝟙 B := by
      apply (cancel_epi f.p).mp
      rw [← Category.assoc, hb2, Category.assoc, hb1]
      simp
    exact ⟨⟨g1, g2, a12, a21⟩, ⟨b1, b2, b12, b21⟩, h, hg1.symm, hb1.symm⟩

end OMA.Helpers.ExtensionOrbit

open OMA.Helpers.ExtensionOrbit in
theorem OMA.solution : type_of% @OMA.S_mo_255029.main := by
  intro D _ _ A B e f
  refine ⟨orbit_iff e f, fun hz => ⟨fun ⟨h⟩ => ?_, fun ⟨_, _, h, _, _⟩ => ⟨h⟩⟩⟩
  exact (orbit_iff e f).mpr ⟨h, hz _, hz _⟩
