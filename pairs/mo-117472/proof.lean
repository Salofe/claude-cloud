import OMAStatements.S_mo_117472
import Mathlib

namespace OMA.Helpers.Mo117472
open CategoryTheory CategoryTheory.Limits OMA.S_mo_117472

theorem d_succ (s : Bool) (j : ℕ) :
    (rowComplex s).d (j + 1) j = alternatingDifferential s j := by
  simp [rowComplex, ChainComplex.of_d]

theorem d_zero (s : Bool) : (rowComplex s).d 0 0 = 0 :=
  (rowComplex s).shape _ _ (by simp)

theorem exactAt_of (s : Bool) (j : ℕ)
    (h : (alternatingDifferential s j = 𝟙 _ ∧ (rowComplex s).d j ((ComplexShape.down ℕ).next j) = 0) ∨
      (alternatingDifferential s j = 0 ∧
        (rowComplex s).d j ((ComplexShape.down ℕ).next j) = 𝟙 _)) :
    IsZero ((rowComplex s).homology j) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (j + 1) j _ (ChainComplex.prev ℕ j) rfl]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ShortComplex.exact_iff_epi _ h2]
    show Epi ((rowComplex s).d (j + 1) j)
    rw [d_succ, h1]; exact @IsIso.epi_of_iso _ _ _ _ (𝟙 RationalLine) (IsIso.id RationalLine)
  · rw [ShortComplex.exact_iff_mono _ (by show (rowComplex s).d (j + 1) j = 0; rw [d_succ, h1]; rfl)]
    show Mono ((rowComplex s).d j _)
    rw [h2]; exact @IsIso.mono_of_iso _ _ _ _ (𝟙 ((rowComplex s).X j)) (IsIso.id _)

theorem alt_eq (s : Bool) (j : ℕ) :
    alternatingDifferential s j = if (j % 2 = 0) = (s = true) then 𝟙 _ else 0 := rfl

theorem iso_two : IsIso ((2 : ℚ) • 𝟙 RationalLine) :=
  ⟨⟨(1 / 2 : ℚ) • 𝟙 RationalLine, by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]; norm_num,
    by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]; norm_num⟩⟩

end OMA.Helpers.Mo117472

open CategoryTheory CategoryTheory.Limits OMA.S_mo_117472 OMA.Helpers.Mo117472 in
theorem OMA.solution : type_of% @OMA.S_mo_117472.main := by
  refine ⟨fun n => ⟨rfl, iso_two⟩, fun n => ?_, fun n => ?_, ?_⟩
  · apply exactAt_of
    rcases n with _ | m
    · left
      refine ⟨by rw [alt_eq]; simp, ?_⟩
      rw [ChainComplex.next_nat_zero]; exact d_zero true
    · rw [ChainComplex.next_nat_succ, d_succ]
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm
      · right
        refine ⟨by rw [alt_eq]; simp; omega, by rw [alt_eq]; simp [hm] <;> rfl⟩
      · left
        refine ⟨by rw [alt_eq]; simp; omega, by rw [alt_eq]; simp [hm] <;> rfl⟩
  · apply exactAt_of
    rw [ChainComplex.next_nat_succ, d_succ]
    rcases Nat.mod_two_eq_zero_or_one n with hm | hm
    · left
      refine ⟨by rw [alt_eq]; simp; omega, by rw [alt_eq]; simp [hm] <;> rfl⟩
    · right
      refine ⟨by rw [alt_eq]; simp; omega, by rw [alt_eq]; simp [hm] <;> rfl⟩
  · have h10 : (rowComplex false).d 1 0 = 0 := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, d_succ, alt_eq]; simp <;> rfl
    let e1 := (rowComplex false).isoHomologyπ 1 0 (ChainComplex.prev ℕ 0) h10
    let e2 := (rowComplex false).iCyclesIso 0 0 ChainComplex.next_nat_zero (d_zero false)
    have hX : (rowComplex false).X 0 = RationalLine := rfl
    refine ⟨e1.symm ≪≫ e2 ≪≫ eqToIso hX, ?_⟩
    have hn : e1.hom ≫ HomologicalComplex.homologyMap (doubleMap false) 0 =
        HomologicalComplex.cyclesMap (doubleMap false) 0 ≫ e1.hom := by
      simp only [e1, HomologicalComplex.isoHomologyπ_hom]
      first
        | exact (HomologicalComplex.homologyπ_naturality (doubleMap false) 0).symm
        | exact (HomologicalComplex.homologyπ_naturality (doubleMap false) 0)
    have hc : HomologicalComplex.cyclesMap (doubleMap false) 0 ≫ e2.hom =
        e2.hom ≫ (doubleMap false).f 0 := by
      simp only [e2, HomologicalComplex.iCyclesIso_hom]
      exact HomologicalComplex.cyclesMap_i (doubleMap false) 0
    rw [← cancel_epi e1.hom]
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% hn, Iso.hom_inv_id_assoc, reassoc_of% hc]
    rfl
