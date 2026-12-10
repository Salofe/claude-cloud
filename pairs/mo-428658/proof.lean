import OMAStatements.S_mo_428658

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_428658.main := by
  intro n M μ _ _
  set S := OMA.S_mo_428658.entrySum M
  have hbound : ∀ R : Matrix.orthogonalGroup (Fin n) ℝ, |Matrix.trace (R.val * M)| ≤ S := by
    intro R
    have hR : R.val ∈ Matrix.unitaryGroup (Fin n) ℝ := R.2
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    calc |∑ i, ∑ j, R.val i j * M j i| ≤ ∑ i, ∑ j, |R.val i j * M j i| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |M j i| := by
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum; intro j _
          rw [abs_mul]
          have h1 : |R.val i j| ≤ 1 := by
            have := entry_norm_bound_of_unitary hR i j
            rwa [Real.norm_eq_abs] at this
          nlinarith [abs_nonneg (M j i), abs_nonneg (R.val i j)]
      _ = S := by
          simp only [S, OMA.S_mo_428658.entrySum]
          rw [Finset.sum_comm]
  have hcont : Continuous (fun R : Matrix.orthogonalGroup (Fin n) ℝ =>
      Real.exp (Matrix.trace (R.val * M))) := by
    apply Real.continuous_exp.comp
    apply Continuous.matrix_trace
    exact (continuous_subtype_val).matrix_mul continuous_const
  have hmeas : AEStronglyMeasurable (fun R : Matrix.orthogonalGroup (Fin n) ℝ =>
      Real.exp (Matrix.trace (R.val * M))) μ := hcont.aestronglyMeasurable
  have hint : Integrable (fun R : Matrix.orthogonalGroup (Fin n) ℝ =>
      Real.exp (Matrix.trace (R.val * M))) μ := by
    refine Integrable.of_bound hmeas (Real.exp S) (Filter.Eventually.of_forall fun R => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (le_of_abs_le (hbound R))
  constructor
  · calc Real.exp (-S) = ∫ _R : Matrix.orthogonalGroup (Fin n) ℝ, Real.exp (-S) ∂μ := by simp
      _ ≤ _ := integral_mono (integrable_const _) hint fun R =>
          Real.exp_le_exp.mpr (neg_le_of_abs_le (hbound R))
  · calc (∫ R : Matrix.orthogonalGroup (Fin n) ℝ, Real.exp (Matrix.trace (R.val * M)) ∂μ)
        ≤ ∫ _R : Matrix.orthogonalGroup (Fin n) ℝ, Real.exp S ∂μ :=
          integral_mono hint (integrable_const _) fun R =>
            Real.exp_le_exp.mpr (le_of_abs_le (hbound R))
      _ = Real.exp S := by simp
