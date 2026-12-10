import OMAStatements.S_mo_353425

namespace OMA.Helpers

theorem mo353425_lt (n : ℕ) (X Y : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hlt : Module.finrank ℝ Y < Module.finrank ℝ X) :
    1 < Metric.hausdorffEDist
      ((X : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1)
      ((Y : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1) := by
  have hYo := Submodule.finrank_add_finrank_orthogonal Y
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq X Yᗮ
  have hle := Submodule.finrank_le (X ⊔ Yᗮ)
  rw [finrank_euclideanSpace_fin] at hYo hle
  have hpos : 0 < Module.finrank ℝ ↥(X ⊓ Yᗮ) := by omega
  have hne : X ⊓ Yᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  set u := ‖x‖⁻¹ • x with hu
  have huX : u ∈ X := X.smul_mem _ (Submodule.mem_inf.mp hx).1
  have huY : u ∈ Yᗮ := Yᗮ.smul_mem _ (Submodule.mem_inf.mp hx).2
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
  have hmem : u ∈ (X : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1 :=
    ⟨huX, by rw [mem_sphere_zero_iff_norm]; exact hun⟩
  refine lt_of_lt_of_le ?_ (Metric.infEDist_le_hausdorffEDist_of_mem hmem)
  have h2 : (1 : ENNReal) < ENNReal.ofReal (Real.sqrt 2) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine lt_of_lt_of_le h2 (Metric.le_infEDist.mpr fun y hy => ?_)
  obtain ⟨hyY, hy1⟩ := hy
  rw [mem_sphere_zero_iff_norm] at hy1
  have hin : inner ℝ u y = 0 := Submodule.inner_left_of_mem_orthogonal hyY huY
  have hd : dist u y = Real.sqrt 2 := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, hun, hy1, hin]
    norm_num
  rw [edist_dist, hd]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_353425.main := by
  intro n X Y hne
  rcases lt_or_gt_of_ne hne with h | h
  · rw [Metric.hausdorffEDist_comm]
    exact OMA.Helpers.mo353425_lt n Y X h
  · exact OMA.Helpers.mo353425_lt n X Y h
