import OMAStatements.S_mo_304453

namespace OMA.Helpers

open MeasureTheory OMA.S_mo_304453
open scoped ENNReal

theorem m304_trans {X : Type*} [MeasurableSpace X] {a b c : Measure X}
    (h1 : Dominated a b) (h2 : Dominated b c) : Dominated a c := by
  obtain ⟨C1, h1⟩ := h1
  obtain ⟨C2, h2⟩ := h2
  refine ⟨C1 * C2, ?_⟩
  rw [Measure.le_iff'] at h1 h2 ⊢
  intro s
  calc a s ≤ (C1 : ℝ≥0∞) * b s := by simpa using h1 s
    _ ≤ (C1 : ℝ≥0∞) * ((C2 : ℝ≥0∞) * c s) := by
        gcongr; simpa using h2 s
    _ = ((C1 * C2 : NNReal) : ℝ≥0∞) • c s := by push_cast; rw [smul_eq_mul, mul_assoc]
    _ = (((C1 * C2 : NNReal) : ℝ≥0∞) • c) s := rfl

theorem m304_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y}
    (hf : Measurable f) {a b : Measure X} (h : Dominated a b) :
    Dominated (a.map f) (b.map f) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  calc a.map f ≤ ((C : ℝ≥0∞) • b).map f := Measure.map_mono hC hf
    _ = (C : ℝ≥0∞) • b.map f := Measure.map_smul _ _ _

theorem m304_iff {X : Type*} [MeasurableSpace X] (ν ρ : Measure X) [SigmaFinite ν]
    [SigmaFinite ρ] (hac : ν ≪ ρ) : BoundedDerivative ν ρ ↔ Dominated ν ρ := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    calc ν = ρ.withDensity (ν.rnDeriv ρ) := (Measure.withDensity_rnDeriv_eq ν ρ hac).symm
      _ ≤ ρ.withDensity (fun _ => (C : ℝ≥0∞)) := withDensity_mono hC
      _ = (C : ℝ≥0∞) • ρ := withDensity_const _
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rcases eq_or_ne C 0 with h0 | h0
    · subst h0
      have hν : ν = 0 := by
        apply le_antisymm _ (Measure.zero_le ν)
        simpa using hC
      subst hν
      filter_upwards [Measure.rnDeriv_zero ρ] with x hx
      rw [hx]; exact zero_le
    · have hle : (C⁻¹ • ν) ≤ ρ := by
        rw [Measure.le_iff'] at hC ⊢
        intro s
        have := hC s
        simp only [Measure.smul_apply, smul_eq_mul, ENNReal.smul_def] at this ⊢
        calc ((C⁻¹ : NNReal) : ℝ≥0∞) * ν s ≤ ((C⁻¹ : NNReal) : ℝ≥0∞) * ((C : ℝ≥0∞) * ρ s) := by
              gcongr
          _ = ρ s := by
              rw [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ h0, ENNReal.coe_one, one_mul]
      have h1 := Measure.rnDeriv_le_one_of_le hle
      have h2 := Measure.rnDeriv_smul_left' ν ρ C⁻¹
      filter_upwards [h1, h2] with x hx1 hx2
      rw [hx2] at hx1
      simp only [Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, Pi.one_apply] at hx1
      have hCpos : (0 : ℝ≥0∞) < (C : ℝ≥0∞) := by
        rw [ENNReal.coe_pos]; exact pos_iff_ne_zero.mpr h0
      calc ν.rnDeriv ρ x = (C : ℝ≥0∞) * (((C⁻¹ : NNReal) : ℝ≥0∞) * ν.rnDeriv ρ x) := by
            rw [← mul_assoc, ← ENNReal.coe_mul, mul_inv_cancel₀ h0, ENNReal.coe_one, one_mul]
        _ ≤ (C : ℝ≥0∞) * 1 := by gcongr
        _ = C := mul_one _

end OMA.Helpers

open MeasureTheory OMA.S_mo_304453 OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_304453.main := by
  intro X Y _ _ f hf μ μ' ν ν' _ _ _ _ hν hν' hμμ' hμ'μ hνν' hν'ν
  refine ⟨m304_iff ν _ hν, ?_⟩
  rw [m304_iff ν _ hν, m304_iff ν' _ hν']
  constructor
  · intro h
    exact m304_trans hν'ν (m304_trans h (m304_map hf hμμ'))
  · intro h
    exact m304_trans hνν' (m304_trans h (m304_map hf hμ'μ))
