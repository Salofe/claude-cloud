import OMAStatements.S_mo_416078

open OMA.S_mo_416078

namespace OMA.Helpers

noncomputable def gm416078_comp : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ (ℤ →₀ ℂ)) :=
  Finsupp.lsum ℂ (fun i => (Finsupp.lsingle i).comp (Finsupp.lsingle i))

theorem gm416078_comp_single (i : ℤ) (c : ℂ) :
    gm416078_comp (Finsupp.single i c) = Finsupp.single i (Finsupp.single i c) := by
  simp [gm416078_comp]

theorem gm416078_comp_apply (v : ℤ →₀ ℂ) (j : ℤ) :
    gm416078_comp v j = Finsupp.single j (v j) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw]
  | single i c =>
    rw [gm416078_comp_single]
    by_cases h : i = j
    · subst h; simp
    · simp [Finsupp.single_apply, h]

noncomputable def gm416078_D : Weights (ℤ →₀ ℂ) where
  comp := gm416078_comp
  total v := by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw =>
      rw [map_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hv, hw]
    | single i c =>
      rw [gm416078_comp_single, Finsupp.sum_single_index rfl]
  proj v i j := by
    rw [gm416078_comp_apply v i, gm416078_comp_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [Finsupp.single_apply, h, Ne.symm h]

end OMA.Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416078.main) := by
  intro h
  obtain ⟨E, hE⟩ := h (ℤ →₀ ℂ) OMA.Helpers.gm416078_D
  let f : (ℤ →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.lsum ℂ (fun _ => LinearMap.id)
  have hf : ∀ k : ℤ, f (Finsupp.single k 1) = 1 := fun k => by simp [f]
  set S := (E.comp f).support
  let k : ℤ := 1 + ∑ i ∈ S, |i|
  have hk : ∀ i ∈ S, 1 ≤ i + k := by
    intro i hi
    have h1 : |i| ≤ ∑ j ∈ S, |j| := Finset.single_le_sum (f := fun j => |j|) (fun j _ => abs_nonneg j) hi
    have h2 := neg_abs_le i
    show 1 ≤ i + (1 + ∑ j ∈ S, |j|)
    linarith
  let c : ℤ → ℂ := fun i => (E.comp f i) (Finsupp.single k 1)
  set C : ℝ := ∑ i ∈ S, ‖c i‖
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  set t : ℝ := 1 / (C + 2)
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have htC : t * C < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by linarith)]; linarith
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have key := hE (Units.mk0 (t : ℂ) htc) f (Finsupp.single k 1)
  have hDact : act OMA.Helpers.gm416078_D (Units.mk0 (t : ℂ) htc) (Finsupp.single k 1) =
      ((t : ℂ) ^ k) • Finsupp.single k 1 := by
    unfold act
    change (OMA.Helpers.gm416078_comp (Finsupp.single k 1)).sum _ = _
    rw [OMA.Helpers.gm416078_comp_single, Finsupp.sum_single_index (by simp)]
    rfl
  rw [hDact, map_smul, hf] at key
  have hEact : act E (Units.mk0 (t : ℂ) htc) f (Finsupp.single k 1) =
      ∑ i ∈ S, (t : ℂ) ^ i * c i := by
    unfold act Finsupp.sum
    rw [LinearMap.sum_apply]
    rfl
  rw [hEact, smul_eq_mul, Finset.mul_sum] at key
  have hnorm : ‖∑ i ∈ S, (t : ℂ) ^ k * ((t : ℂ) ^ i * c i)‖ ≤ t * C := by
    refine (norm_sum_le _ _).trans ?_
    rw [show t * C = ∑ i ∈ S, t * ‖c i‖ by rw [Finset.mul_sum]]
    apply Finset.sum_le_sum
    intro i hi
    rw [← mul_assoc, ← zpow_add₀ htc, norm_mul, norm_zpow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht0]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc t ^ (k + i) ≤ t ^ (1 : ℤ) :=
          zpow_le_zpow_right_of_le_one₀ ht0 ht1 (by linarith [hk i hi])
      _ = t := zpow_one t
  rw [key, norm_one] at hnorm
  linarith
