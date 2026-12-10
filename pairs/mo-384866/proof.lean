import OMAStatements.S_mo_384866

namespace OMA.Helpers
open OMA.S_mo_384866

noncomputable def mono384866W (t : ℝ) : ℂ :=
  (1 / 2 : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I * (t : ℂ))

theorem mono384866_sq (t : ℝ) : (mono384866W t) ^ 2 = loop (1 / 4) t := by
  unfold mono384866W loop
  rw [mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

end OMA.Helpers

open OMA.S_mo_384866 OMA.Helpers in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384866.main) := by
  intro H
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => z) disk := differentiableOn_id
  have hsm : ∀ z ∈ disk, ∀ w : fiber (fun z : ℂ => z) z, 2 * w.val ≠ 0 := by
    intro z hz w hw
    have h0 : w.val = 0 := by simpa using hw
    have := w.property
    rw [h0] at this
    exact hz.1 (by simpa using this.symm)
  have hT : ∀ z ∈ disk, ∀ p : ℕ, ∀ T : (hodge (fun z : ℂ => z) z (p : ℤ)) →ₗ[ℂ]
      (hodge (fun z : ℂ => z) z ((p : ℤ) - 1)), T = 0 := by
    intro z _ p T
    refine LinearMap.ext fun x => Subtype.ext ?_
    by_cases hp : (p : ℤ) = 0
    · have hx := (T x).property
      have hne : (p : ℤ) - 1 ≠ 0 := by omega
      simp only [hodge, hne, if_false, Submodule.mem_bot] at hx
      simp only [LinearMap.zero_apply, ZeroMemClass.coe_zero]
      exact hx
    · have hx := x.property
      simp only [hodge, hp, if_false, Submodule.mem_bot] at hx
      have : x = 0 := Subtype.ext hx
      simp [this]
  have hcont : Continuous mono384866W := by
    unfold mono384866W
    fun_prop
  have hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, (mono384866W t) ^ 2 = (fun z : ℂ => z) (loop (1 / 4) t) :=
    fun t _ => mono384866_sq t
  have h0 : mono384866W 0 = 1 / 2 := by simp [mono384866W]
  have h1 : mono384866W 1 = -(1 / 2) := by
    simp [mono384866W, Complex.exp_pi_mul_I]
  have e0 : (mono384866W 0) ^ 2 = (fun z : ℂ => z) (((1 / 4 : ℝ)) : ℂ) := by
    rw [h0]; push_cast; ring
  have e1 : (mono384866W 1) ^ 2 = (fun z : ℂ => z) (((1 / 4 : ℝ)) : ℂ) := by
    rw [h1]; push_cast; ring
  have key := H (fun z => z) hdiff hsm hT (1 / 4) (by norm_num) (by norm_num) mono384866W hcont hw
    (fun u => if u.val = 1 / 2 then 1 else 0) e0 e1
  simp only [h0, h1, if_true] at key
  norm_num at key
