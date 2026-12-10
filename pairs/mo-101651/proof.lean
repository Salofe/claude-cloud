import OMAStatements.S_mo_101651

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_101651.main := by
  intro n M b i A c hdet
  constructor
  · rintro ⟨x, hx, hx0⟩ j
    have hcr : cramer A c = A.det • x := by
      rw [cramer_eq_adjugate_mulVec, ← hx, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    have hj : (A.updateCol j c).det = A.det * x j := by
      rw [← cramer_apply, hcr, Pi.smul_apply, smul_eq_mul]
    rw [hj, ← mul_assoc]
    exact mul_nonneg (mul_self_nonneg _) (hx0 j)
  · intro hpos
    refine ⟨(A.det)⁻¹ • cramer A c, ?_, fun j => ?_⟩
    · rw [mulVec_smul, mulVec_cramer, smul_smul, inv_mul_cancel₀ hdet, one_smul]
    · rw [Pi.smul_apply, smul_eq_mul, cramer_apply]
      have h2 : 0 < A.det * A.det := mul_self_pos.mpr hdet
      have : (A.det)⁻¹ * (A.updateCol j c).det =
          (A.det * (A.updateCol j c).det) / (A.det * A.det) := by
        field_simp
      rw [this]
      exact div_nonneg (hpos j) h2.le
