import OMAStatements.S_mo_466125
import Mathlib

namespace OMA.Helpers.Mo466125
open OMA.S_mo_466125

/-- The determinant as a function on O(2). -/
noncomputable def dt : G 2 → ℝ := fun g => g.val.det

theorem dt_mul (a b : G 2) : dt (a * b) = dt a * dt b := by
  simp only [dt]
  exact Matrix.det_mul _ _

theorem dt_one : dt 1 = 1 := by simp [dt]

theorem dt_cont : Continuous dt :=
  (continuous_id.matrix_det).comp continuous_subtype_val

/-- The reflection diag(-1, 1). -/
def refl0 : G 2 := ⟨!![-1, 0; 0, 1], by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

theorem dt_refl0 : dt refl0 = -1 := by
  simp [dt, refl0, Matrix.det_fin_two]

theorem block_refl0 : block 1 refl0 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [refl0]

theorem mem_V (f : G 2 → ℝ) : f ∈ Submodule.span ℝ {dt} ↔ ∃ c : ℝ, f = c • dt :=
  by simp [Submodule.mem_span_singleton, eq_comm]

end OMA.Helpers.Mo466125

open OMA.Helpers.Mo466125 OMA.S_mo_466125 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466125.main) := by
  intro h
  have hV0 : Submodule.span ℝ {dt} ≠ ⊥ := by
    intro e
    have : dt ∈ Submodule.span ℝ {dt} := Submodule.subset_span rfl
    rw [e, Submodule.mem_bot] at this
    have := congrFun this 1
    rw [dt_one] at this
    norm_num at this
  have hstab : ∀ W : Submodule ℝ (G 2 → ℝ), W ≤ Submodule.span ℝ {dt} → ∀ f ∈ W,
      ∀ a : G 2, (fun x => f (a * x)) = dt a • f := by
    intro W hW f hf a
    obtain ⟨c, rfl⟩ := (mem_V f).mp (hW hf)
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, dt_mul]
    ring
  have hst : stable (Submodule.span ℝ {dt}) := by
    intro f hf a
    rw [hstab _ le_rfl f hf a]
    exact Submodule.smul_mem _ _ hf
  have hirr : ∀ W ≤ Submodule.span ℝ {dt}, stable W → W = ⊥ ∨ W = Submodule.span ℝ {dt} := by
    intro W hW _
    by_cases hW0 : W = ⊥
    · exact Or.inl hW0
    · right
      apply le_antisymm hW
      obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
      obtain ⟨c, rfl⟩ := (mem_V w).mp (hW hwW)
      have hc : c ≠ 0 := by rintro rfl; exact hw0 (zero_smul _ _)
      rw [Submodule.span_le, Set.singleton_subset_iff]
      have := W.smul_mem c⁻¹ hwW
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  have hfun : ∀ f ∈ Submodule.span ℝ {dt}, Continuous f ∧ ∀ a, special 1 a → ∀ x, f (x * a) = f x := by
    intro f hf
    obtain ⟨c, rfl⟩ := (mem_V f).mp hf
    refine ⟨continuous_const.mul dt_cont, fun a ha x => ?_⟩
    have hda : dt a = 1 := ha.2
    simp only [Pi.smul_apply, smul_eq_mul, dt_mul, hda, mul_one]
  obtain ⟨f, hf, hf0, -, hright⟩ :=
    h 2 1 one_pos (by norm_num) _ hV0 hst hirr hfun
  obtain ⟨c, rfl⟩ := (mem_V f).mp hf
  have e := hright refl0 block_refl0 1
  simp only [Pi.smul_apply, smul_eq_mul, dt_mul, dt_refl0, dt_one] at e
  have hc : c = 0 := by linarith
  exact hf0 (by rw [hc, zero_smul])
