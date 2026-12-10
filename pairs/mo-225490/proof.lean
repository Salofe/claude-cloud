import OMAStatements.S_mo_225490
import Mathlib

/-!
Proof for mo-225490. The trace-free part of a block-diagonal matrix with n equal blocks
is the block-diagonal matrix of the trace-free part, and the L2 operator norm of a
block-diagonal matrix with equal blocks is at most the norm of one block, since the
squared norm of the image splits as a sum over blocks.
-/

open scoped Matrix.Norms.L2Operator
open Matrix

namespace OMA.Helpers

theorem blockDiag225490_norm {r n : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) :
    ‖blockDiagonal (fun _ : Fin n => B)‖ ≤ ‖B‖ := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => ?_)
  set xk : Fin n → EuclideanSpace ℂ (Fin r) := fun k => (EuclideanSpace.equiv (Fin r) ℂ).symm (fun j => x (j, k))
  have hk : ∀ k, ‖(EuclideanSpace.equiv (Fin r) ℂ).symm (B *ᵥ xk k)‖ ≤ ‖B‖ * ‖xk k‖ :=
    fun k => l2_opNorm_mulVec B (xk k)
  have hmv : ∀ i k, (blockDiagonal (fun _ : Fin n => B) *ᵥ (x : Fin r × Fin n → ℂ)) (i, k) = (B *ᵥ xk k) i := by
    intro i k
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply', xk]
    rw [Finset.sum_comm]
    simp
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [LinearEquiv.trans_apply]
  have e : ∀ i, ((LinearMap.toContinuousLinearMap (toEuclideanLin (blockDiagonal fun _ : Fin n => B))) x).ofLp i
      = (blockDiagonal (fun _ : Fin n => B) *ᵥ (x : Fin r × Fin n → ℂ)) i := fun i => rfl
  simp only [e, Fintype.sum_prod_type, hmv]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun k _ => ?_)
  have h1 := hk k
  have h2 : ‖(EuclideanSpace.equiv (Fin r) ℂ).symm (B *ᵥ (xk k).ofLp)‖ ^ 2 ≤ (‖B‖ * ‖xk k‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq] at h2
  simpa [xk] using h2

theorem traceFree225490_blockDiag {r n : ℕ} (hn : 0 < n) (A : Matrix (Fin r) (Fin r) ℂ) :
    OMA.S_mo_225490.traceFree (blockDiagonal (fun _ : Fin n => A)) =
      blockDiagonal (fun _ : Fin n => OMA.S_mo_225490.traceFree A) := by
  unfold OMA.S_mo_225490.traceFree
  have hc : (blockDiagonal (fun _ : Fin n => A)).trace / (Fintype.card (Fin r × Fin n) : ℂ) =
      A.trace / (Fintype.card (Fin r) : ℂ) := by
    rw [trace_blockDiagonal]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod, nsmul_eq_mul,
      Nat.cast_mul]
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  rw [hc]
  ext ⟨i, k⟩ ⟨j, k'⟩
  simp only [Matrix.sub_apply, Matrix.smul_apply, blockDiagonal_apply', one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases h : k = k' <;> by_cases h' : i = j <;> simp [h, h', blockDiagonal_apply']

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_225490.main := by
  intro r n _ hn A
  rw [OMA.Helpers.traceFree225490_blockDiag hn]
  exact OMA.Helpers.blockDiag225490_norm _
