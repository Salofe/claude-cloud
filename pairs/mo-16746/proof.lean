import OMAStatements.S_mo_16746
import Mathlib

namespace OMA.Helpers

open OMA.S_mo_16746


theorem m167_D_mul (g h : EuclideanSpace ℝ (Fin 3) → ℝ) (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) (hg : DifferentiableAt ℝ g x)
    (hh : DifferentiableAt ℝ h x) :
    D (fun y => g y * h y) i x = D g i x * h x + g x * D h i x := by
  unfold D
  rw [fderiv_fun_mul hg hh]
  simp only [ContinuousLinearMap.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem m167_D_sub (g h : EuclideanSpace ℝ (Fin 3) → ℝ) (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) (hg : DifferentiableAt ℝ g x)
    (hh : DifferentiableAt ℝ h x) :
    D (fun y => g y - h y) i x = D g i x - D h i x := by
  unfold D
  rw [fderiv_fun_sub hg hh]
  rfl

theorem m167_D_add (g h : EuclideanSpace ℝ (Fin 3) → ℝ) (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) (hg : DifferentiableAt ℝ g x)
    (hh : DifferentiableAt ℝ h x) :
    D (fun y => g y + h y) i x = D g i x + D h i x := by
  unfold D
  rw [fderiv_fun_add hg hh]
  rfl

theorem m167_coord_diff (j : Fin 3) : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin 3) => y j) :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiable

theorem m167_D_coord (j i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    D (fun y : EuclideanSpace ℝ (Fin 3) => y j) i x = if j = i then 1 else 0 := by
  unfold D
  have : (fun y : EuclideanSpace ℝ (Fin 3) => y j) = ⇑(EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := rfl
  rw [this, ContinuousLinearMap.fderiv]
  simp

/-- Second partial derivative `∂_i ∂_j f`. -/
noncomputable def m167s (f : EuclideanSpace ℝ (Fin 3) → ℝ) (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem m167_D_D (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ContDiff ℝ 2 f) (i j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    D (D f j) i x = m167s f i j x := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  unfold D m167s
  rw [fderiv_clm_apply (hd x) (differentiableAt_const _)]
  simp

theorem m167_Ddiff (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ContDiff ℝ 2 f) (j : Fin 3) : Differentiable ℝ (D f j) := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  intro x
  exact (hd x).clm_apply (differentiableAt_const _)

theorem m167_DL (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ContDiff ℝ 2 f) (i j k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    D (L i j f) k x = ((if i = k then 1 else 0) * D f j x + x i * m167s f k j x) -
      ((if j = k then 1 else 0) * D f i x + x j * m167s f k i x) := by
  have hc := m167_coord_diff
  have hD := m167_Ddiff f hf
  show D (fun y => y i * D f j y - y j * D f i y) k x = _
  rw [m167_D_sub _ _ _ _ ((hc i x).fun_mul (hD j x)) ((hc j x).fun_mul (hD i x)),
    m167_D_mul _ _ _ _ (hc i x) (hD j x), m167_D_mul _ _ _ _ (hc j x) (hD i x),
    m167_D_coord, m167_D_coord, m167_D_D f hf, m167_D_D f hf]

theorem m167_DEul (f : EuclideanSpace ℝ (Fin 3) → ℝ) (hf : ContDiff ℝ 2 f) (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    D (Eul f) k x = ∑ i, ((if i = k then 1 else 0) * D f i x + x i * m167s f k i x) := by
  have hc := m167_coord_diff
  have hD := m167_Ddiff f hf
  show D (fun y => ∑ i, y i * D f i y) k x = _
  simp only [Fin.sum_univ_three]
  rw [m167_D_add _ _ _ _ (((hc 0 x).fun_mul (hD 0 x)).fun_add ((hc 1 x).fun_mul (hD 1 x)))
      ((hc 2 x).fun_mul (hD 2 x)),
    m167_D_add _ _ _ _ ((hc 0 x).fun_mul (hD 0 x)) ((hc 1 x).fun_mul (hD 1 x)),
    m167_D_mul _ _ _ _ (hc 0 x) (hD 0 x), m167_D_mul _ _ _ _ (hc 1 x) (hD 1 x),
    m167_D_mul _ _ _ _ (hc 2 x) (hD 2 x),
    m167_D_coord, m167_D_coord, m167_D_coord, m167_D_D f hf, m167_D_D f hf, m167_D_D f hf]

theorem m167_lap (f : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Laplacian.laplacian f x = ∑ i, m167s f i i x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun _ ℝ)]
  simp [iteratedFDeriv_two_apply, m167s, EuclideanSpace.basisFun_apply]

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_16746.main := by
  intro f hf x
  have e1 : ∀ i j, OMA.S_mo_16746.L i j (OMA.S_mo_16746.L i j f) x =
      x i * OMA.S_mo_16746.D (OMA.S_mo_16746.L i j f) j x -
        x j * OMA.S_mo_16746.D (OMA.S_mo_16746.L i j f) i x := fun _ _ => rfl
  have e2 : OMA.S_mo_16746.Eul (OMA.S_mo_16746.Eul f) x =
      ∑ i, x i * OMA.S_mo_16746.D (OMA.S_mo_16746.Eul f) i x := rfl
  have e3 : OMA.S_mo_16746.Eul f x = ∑ i, x i * OMA.S_mo_16746.D f i x := rfl
  rw [e1, e1, e1, e2, e3, m167_lap, EuclideanSpace.real_norm_sq_eq]
  simp only [m167_DL f hf, m167_DEul f hf, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.reduceEq, if_true, if_false]
  ring
