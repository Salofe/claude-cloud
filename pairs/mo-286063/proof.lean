import OMAStatements.S_mo_286063

open AlgebraicGeometry CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_286063.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [IsFinite.SpecMap_iff]
    show (algebraMap ℝ ℂ).Finite
    rw [RingHom.finite_algebraMap]
    infer_instance
  · rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    show (algebraMap ℝ ℂ).Etale
    rw [RingHom.etale_algebraMap]
    have : Algebra.FormallyEtale ℝ ℂ := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
    constructor
    · exact this
    · exact Algebra.FinitePresentation.of_finiteType.mp inferInstance
  · infer_instance
  · constructor
    intro f
    let φ := (Spec.preimage f).hom
    have h : φ Complex.I * φ Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    nlinarith [mul_self_nonneg (φ Complex.I)]
