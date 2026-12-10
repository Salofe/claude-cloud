# arxiv-2309.13370  PROVE (cofactor identity for a 3x3 real matrix)

## Formal claim
For M : Matrix (Fin 3) (Fin 3) Real with M.det != 0:
  M.det • ((M⁻¹)ᵀ *ᵥ (Pi.single 2 1)) = (fun i => M i 0) ⨯₃ (fun i => M i 1)
i.e. det M times the third row of the inverse equals the cross product of the first two columns. True
(sympy: difference simplifies to 0). Equation (1.19) of the paper; nothing open here.

## Proof
1. Matrix.inv_def : M⁻¹ = Ring.inverse M.det • M.adjugate; Ring.inverse_eq_inv' turns Ring.inverse into the field inverse.
2. ((M⁻¹)ᵀ *ᵥ e_2) i = M⁻¹ 2 i = (det M)⁻¹ * adjugate M 2 i (Matrix.mulVec, dotProduct, Fin.sum_univ_three,
   Pi.single_apply, Matrix.transpose_apply).
3. det M * ((det M)⁻¹ * a) = a since det M != 0 (mul_inv_cancel_left₀).
4. Matrix.adjugate_fin_three gives adjugate M 2 = ![M 1 0 * M 2 1 - M 1 1 * M 2 0, -(M 0 0 * M 2 1) + M 0 1 * M 2 0,
   M 0 0 * M 1 1 - M 0 1 * M 1 0], which is cross_apply of the two columns (Matrix.cross_apply in
   Mathlib/LinearAlgebra/CrossProduct.lean, notation scoped in Matrix).

## Suggested script
  intro M hM
  ext i
  fin_cases i <;>
    simp [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_three, cross_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Pi.single_apply, Matrix.transpose_apply, Matrix.smul_apply] <;>
    field_simp <;> ring
If simp leaves det expanded, also give Matrix.det_fin_three; fallback: rw the entries by hand and `field_simp; ring`.

## Size and risk
10-25 lines. Names confirmed by grep: Matrix.inv_def (NonsingularInverse.lean:172), Ring.inverse_eq_inv',
Matrix.adjugate_fin_three (Adjugate.lean:383), cross_apply (CrossProduct.lean:66), Matrix.det_fin_three.
Two open PRs carry this id: check rivals before building.
