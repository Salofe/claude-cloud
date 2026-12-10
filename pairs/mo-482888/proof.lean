import OMAStatements.S_mo_482888
import Mathlib

/-!
Proof for mo-482888. For a degree-five polynomial the discriminant is the determinant of
a 9 by 9 modified Sylvester matrix of f and its derivative. We identify that matrix
entrywise with an explicit array of coefficients, substitute the coefficients of
X^5 + 5 a X^2 - a, and expand the resulting sparse determinant by rows.
-/

namespace OMA.Helpers
open Polynomial

theorem sylv482888 {f : ℂ[X]} (hf : f.natDegree = 5) :
    f.sylvesterDeriv.reindex (finCongr <| by rw [hf]) (finCongr <| by rw [hf]) =
    !![f.coeff 0, 0, 0, 0, 1 * f.coeff 1, 0, 0, 0, 0;
        f.coeff 1, f.coeff 0, 0, 0, 2 * f.coeff 2, 1 * f.coeff 1, 0, 0, 0;
        f.coeff 2, f.coeff 1, f.coeff 0, 0, 3 * f.coeff 3, 2 * f.coeff 2, 1 * f.coeff 1, 0, 0;
        f.coeff 3, f.coeff 2, f.coeff 1, f.coeff 0, 4 * f.coeff 4, 3 * f.coeff 3, 2 * f.coeff 2, 1 * f.coeff 1, 0;
        f.coeff 4, f.coeff 3, f.coeff 2, f.coeff 1, 5 * f.coeff 5, 4 * f.coeff 4, 3 * f.coeff 3, 2 * f.coeff 2, 1 * f.coeff 1;
        f.coeff 5, f.coeff 4, f.coeff 3, f.coeff 2, 0, 5 * f.coeff 5, 4 * f.coeff 4, 3 * f.coeff 3, 2 * f.coeff 2;
        0, f.coeff 5, f.coeff 4, f.coeff 3, 0, 0, 5 * f.coeff 5, 4 * f.coeff 4, 3 * f.coeff 3;
        0, 0, f.coeff 5, f.coeff 4, 0, 0, 0, 5 * f.coeff 5, 4 * f.coeff 4;
        0, 0, 0, 1, 0, 0, 0, 0, 5] := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [sylvesterDeriv, hf, OfNat.ofNat_ne_zero, ↓reduceDIte, sylvester, Fin.addCases,
    Nat.add_one_sub_one, Fin.val_castLT, Set.mem_Icc, Fin.val_fin_le, Fin.val_subNat, Fin.val_cast,
    tsub_le_iff_right, coeff_derivative, eq_rec_constant, dite_eq_ite, Nat.reduceMul, Nat.reduceSub,
    Nat.cast_ofNat, Matrix.reindex_apply, finCongr_symm, Matrix.submatrix_apply, finCongr_apply,
    Fin.cast_mk, Matrix.updateRow_apply, Fin.mk.injEq, Matrix.of_apply, Fin.mk_le_mk, one_mul,
    Matrix.cons_val', Matrix.cons_val_fin_one]
  have hi' : i ∈ Finset.range 9 := Finset.mem_range.mpr hi
  have hj' : j ∈ Finset.range 9 := Finset.mem_range.mpr hj
  fin_cases hi' <;>
  · simp only [and_true, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, Fin.zero_eta,
      le_add_iff_nonneg_left, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
      Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceLeDiff, nonpos_iff_eq_zero,
      OfNat.one_ne_ofNat, ↓reduceIte, zero_add, zero_le]
    fin_cases hj' <;> norm_num [mul_comm]

end OMA.Helpers

namespace OMA.Helpers
open Polynomial

set_option maxHeartbeats 8000000 in
theorem det482888 (a : ℂ) : (!![(-a), 0, 0, 0, 1 * (0), 0, 0, 0, 0;
        (0), (-a), 0, 0, 2 * (5 * a), 1 * (0), 0, 0, 0;
        (5 * a), (0), (-a), 0, 3 * (0), 2 * (5 * a), 1 * (0), 0, 0;
        (0), (5 * a), (0), (-a), 4 * (0), 3 * (0), 2 * (5 * a), 1 * (0), 0;
        (0), (0), (5 * a), (0), 5 * (1), 4 * (0), 3 * (0), 2 * (5 * a), 1 * (0);
        (1), (0), (0), (5 * a), 0, 5 * (1), 4 * (0), 3 * (0), 2 * (5 * a);
        0, (1), (0), (0), 0, 0, 5 * (1), 4 * (0), 3 * (0);
        0, 0, (1), (0), 0, 0, 0, 5 * (1), 4 * (0);
        0, 0, 0, 1, 0, 0, 0, 0, 5] : Matrix (Fin 9) (Fin 9) ℂ).det = 5 ^ 5 * a ^ 4 * (1 - 108 * a ^ 2) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

end OMA.Helpers

open Polynomial OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_482888.main := by
  intro a
  set f : ℂ[X] := X ^ 5 + C (5 * a) * X ^ 2 - C a with hfdef
  have hdeg : f.natDegree = 5 := by rw [hfdef]; compute_degree!
  have c0 : f.coeff 0 = -a := by
    rw [hfdef]; simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_C]; norm_num
  have c1 : f.coeff 1 = 0 := by
    rw [hfdef]; simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_C]; norm_num
  have c2 : f.coeff 2 = 5 * a := by
    rw [hfdef]; simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_C]; norm_num
  have c3 : f.coeff 3 = 0 := by
    rw [hfdef]; simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_C]; norm_num
  have c4 : f.coeff 4 = 0 := by
    rw [hfdef]; simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_C]; norm_num
  have c5 : f.coeff 5 = 1 := by
    rw [hfdef]; simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_C]; norm_num
  rw [discr, ← Matrix.det_reindex_self (finCongr (by rw [hdeg]) :
    Fin (f.natDegree - 1 + f.natDegree) ≃ Fin 9), sylv482888 hdeg, c0, c1, c2, c3, c4, c5,
    det482888, hdeg]
  norm_num
