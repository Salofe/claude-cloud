import OMAStatements.S_mo_16655

namespace OMA.Helpers

open OMA.S_mo_16655

theorem mo16655_gram {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ) :
    gramVolume (A * B) = |Matrix.det A| * gramVolume B := by
  unfold gramVolume
  have e : Matrix.det ((A * B).transpose * (A * B)) =
      Matrix.det A ^ 2 * Matrix.det (B.transpose * B) := by
    rw [Matrix.transpose_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, Matrix.det_transpose]
    ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_16655.main := by
  refine ⟨fun n _ _ A B => OMA.Helpers.mo16655_gram A B, ?_⟩
  intro n _ _ s f f' g hs hf' hf
  exact MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul MeasureTheory.volume hs hf' hf g
