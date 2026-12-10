import OMAStatements.S_mo_476959
import Mathlib

/-! With `r = Xᵀ v` (the residual vector), `X Xᵀ v = a v` and `|v|² = 1` give
`a = vᵀ X Xᵀ v = |r|² = ∑ r_j²`. Each term is at most the sum of nonnegative terms, and a sum of squares
vanishes iff each term does. -/

theorem OMA.solution : type_of% @OMA.S_mo_476959.main := by
  intro n k x v a X residual hv heig
  have hres : ∀ j : Fin n, residual j = ∑ i : Fin k, X i j * v i := by
    intro j; rfl
  have key : a = ∑ j, (residual j) ^ 2 := by
    have hr : residual = X.transpose.mulVec v := by
      funext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]; rfl
    have h1 : v ⬝ᵥ ((X * X.transpose).mulVec v) = a := by
      rw [heig, dotProduct_smul, smul_eq_mul]
      have : v ⬝ᵥ v = 1 := by rw [← hv]; simp only [dotProduct, sq]
      rw [this, mul_one]
    rw [← h1, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hr]
    simp only [dotProduct, sq]
  refine ⟨key, ?_, ?_⟩
  · intro j
    rw [key]
    exact Finset.single_le_sum (f := fun j => (residual j) ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ j)
  · rw [key]
    constructor
    · intro h j
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (residual i))).mp h j
        (Finset.mem_univ j)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    · intro h
      simp [h]
