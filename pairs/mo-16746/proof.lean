import OMAStatements.S_mo_16746
import Mathlib

/-!
Proof idea. With H the (symmetric) second derivative of f, the product rule gives
D (L i j f) k = delta_ki D_j f + x_i H(e_k, e_j) - delta_kj D_i f - x_j H(e_k, e_i), and similarly for
the Euler operator; the Laplacian is the trace of H in the standard orthonormal basis. Both sides
become the same polynomial in the coordinates, first derivatives and H entries.
-/

namespace OMA.Helpers
open OMA.S_mo_16746


theorem mo16746_main : type_of% @OMA.S_mo_16746.main := by
  intro f hf x
  set e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i (1 : ℝ) with he
  have hdf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hdf : ∀ y, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y := fun y =>
    ((hdf1.differentiable (by norm_num)) y).hasFDerivAt
  set H : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ := fun y v w => fderiv ℝ (fderiv ℝ f) y v w with hH
  have hsym : ∀ y v w, H y v w = H y w v := fun y v w =>
    (hf.contDiffAt.isSymmSndFDerivAt (by simp)) v w
  have hD : ∀ j y, HasFDerivAt (D f j) ((fderiv ℝ (fderiv ℝ f) y).flip (e j)) y := by
    intro j y
    have := (hdf y).clm_apply (hasFDerivAt_const (e j) y)
    convert this using 1 <;> first | rfl | simp
  have hcoord : ∀ i y, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => z i) (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) y :=
    fun i y => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have Dof : ∀ (g : EuclideanSpace ℝ (Fin 3) → ℝ) (g' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ), (∀ y, HasFDerivAt g (g' y) y) →
      ∀ k y, D g k y = g' y (e k) := by
    intro g g' h k y; simp only [D, (h y).fderiv, e]
  -- derivative of L i j f
  have hL : ∀ i j y, HasFDerivAt (L i j f)
      ((y i • (fderiv ℝ (fderiv ℝ f) y).flip (e j) + D f j y • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))
       - (y j • (fderiv ℝ (fderiv ℝ f) y).flip (e i) + D f i y • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)))
      y := by
    intro i j y
    exact ((hcoord i y).mul (hD j y)).sub ((hcoord j y).mul (hD i y))
  have hEul : ∀ y, HasFDerivAt (Eul f)
      (∑ i, (y i • (fderiv ℝ (fderiv ℝ f) y).flip (e i) +
        D f i y • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ))) y := by
    intro y
    show HasFDerivAt (fun y => ∑ i, y i * D f i y) _ y
    exact HasFDerivAt.fun_sum (fun i _ => (hcoord i y).mul (hD i y))
  have lap : Laplacian.laplacian f x = ∑ i, H x (e i) (e i) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
    simp [iteratedFDeriv_two_apply, H, e, EuclideanSpace.basisFun_apply]
  have nrm : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp
  have eL : ∀ i j, L i j (L i j f) x = x i * D (L i j f) j x - x j * D (L i j f) i x :=
    fun i j => rfl
  have eE : Eul (Eul f) x = ∑ i, x i * D (Eul f) i x := rfl
  have eE1 : Eul f x = ∑ i, x i * D f i x := rfl
  rw [eL, eL, eL, eE, eE1, lap, nrm]
  simp only [Dof _ _ (hL _ _), Dof _ _ hEul]
  simp [Fin.sum_univ_three, e, PiLp.single_apply]
  have s01 : (fderiv ℝ (fderiv ℝ f) x) (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) =
      (fderiv ℝ (fderiv ℝ f) x) (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := hsym x _ _
  have s12 : (fderiv ℝ (fderiv ℝ f) x) (EuclideanSpace.single 2 1) (EuclideanSpace.single 1 1) =
      (fderiv ℝ (fderiv ℝ f) x) (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) := hsym x _ _
  have s02 : (fderiv ℝ (fderiv ℝ f) x) (EuclideanSpace.single 2 1) (EuclideanSpace.single 0 1) =
      (fderiv ℝ (fderiv ℝ f) x) (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1) := hsym x _ _
  simp only [hH]
  rw [s01, s12, s02]
  ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_16746.main := OMA.Helpers.mo16746_main
