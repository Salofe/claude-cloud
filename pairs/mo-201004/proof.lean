import OMAStatements.S_mo_201004

namespace OMA.Helpers

open Matrix OMA.S_mo_201004

theorem mo201004_upd {n : ℕ} {X : Type*} [TopologicalSpace X] (φ : Fin n → C(X, ℝ))
    (t : Fin n → X) (x : X) (i : Fin n) :
    (coll φ t).updateCol i (fun j => φ j x) = coll φ (Function.update t i x) := by
  ext j k
  rw [updateCol_apply]
  simp only [coll, of_apply]
  by_cases h : k = i
  · subst h
    simp
  · simp [h]

theorem mo201004_cont {n : ℕ} {X : Type*} [TopologicalSpace X] (φ : Fin n → C(X, ℝ)) :
    Continuous (fun t : Fin n → X => |(coll φ t).det|) := by
  apply Continuous.abs
  apply Continuous.matrix_det
  apply continuous_matrix
  intro j i
  simp only [coll, of_apply]
  exact (φ j).continuous.comp (continuous_apply i)

theorem mo201004_expand {n : ℕ} {X : Type*} [TopologicalSpace X] (φ : Fin n → C(X, ℝ))
    (t : Fin n → X) (c : Fin n → ℝ) (x : X) :
    (coll φ t).det * spline φ c x =
      ∑ i, (coll φ (Function.update t i x)).det * spline φ c (t i) := by
  set A := coll φ t with hA
  set v : Fin n → ℝ := fun j => φ j x with hv
  have hc := mulVec_cramer A v
  have hw : ∀ i, cramer A v i = (coll φ (Function.update t i x)).det := by
    intro i
    rw [cramer_apply, mo201004_upd]
  have hvj : ∀ j, A.det * φ j x = ∑ i, A j i * cramer A v i := by
    intro j
    have := congrFun hc j
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [this]
  unfold spline
  rw [Finset.mul_sum]
  have e1 : ∀ j, A.det * (c j * φ j x) = c j * ∑ i, A j i * cramer A v i := by
    intro j
    rw [← hvj j]
    ring
  simp only [e1, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hw i]
  apply Finset.sum_congr rfl
  intro j _
  simp only [hA, coll, of_apply]
  ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_201004.main := by
  intro n _ X _ _ φ ⟨t0, ht0⟩
  obtain ⟨t, -, hmax⟩ := (isCompact_univ (X := Fin n → X)).exists_isMaxOn
    ⟨t0, Set.mem_univ _⟩ (OMA.Helpers.mo201004_cont φ).continuousOn
  have hle : ∀ s, |(OMA.S_mo_201004.coll φ s).det| ≤ |(OMA.S_mo_201004.coll φ t).det| :=
    fun s => hmax (Set.mem_univ s)
  have hpos : 0 < |(OMA.S_mo_201004.coll φ t).det| :=
    lt_of_lt_of_le (abs_pos.mpr ht0) (hle t0)
  refine ⟨t, abs_pos.mp hpos, fun c x => ?_⟩
  set D := (OMA.S_mo_201004.coll φ t).det
  set u := fun i => OMA.S_mo_201004.spline φ c (t i)
  have hexp := OMA.Helpers.mo201004_expand φ t c x
  have h1 : |D| * |OMA.S_mo_201004.spline φ c x| ≤ |D| * ((n : ℝ) * ‖u‖) := by
    rw [← abs_mul, hexp]
    calc |∑ i, (OMA.S_mo_201004.coll φ (Function.update t i x)).det * u i|
        ≤ ∑ i, |(OMA.S_mo_201004.coll φ (Function.update t i x)).det * u i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, |D| * ‖u‖ := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul]
          apply mul_le_mul (hle _) _ (abs_nonneg _) (abs_nonneg _)
          have := norm_le_pi_norm u i
          rwa [Real.norm_eq_abs] at this
      _ = |D| * ((n : ℝ) * ‖u‖) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  exact le_of_mul_le_mul_left h1 hpos
