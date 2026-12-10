import OMAStatements.S_mo_154533
import Mathlib


namespace OMA.Helpers.Mo154533

/-- The indicator of the origin: bounded on every strip, but not analytic. -/
noncomputable def phi0 (s : ℂ) : ℂ := if s = 0 then 1 else 0

theorem phi0_line (σ : ℝ) (hσ : σ ≠ 0) (t : ℝ) :
    phi0 ((σ : ℂ) + (t : ℂ) * Complex.I) = 0 := by
  unfold phi0
  rw [if_neg]
  intro h
  have := congrArg Complex.re h
  simp at this
  exact hσ this

end OMA.Helpers.Mo154533

open OMA.Helpers.Mo154533 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154533.main) := by
  intro h
  have key := h ((1 : ℝ) : EReal) ((2 : ℝ) : EReal) (by exact_mod_cast (by norm_num : (1:ℝ) < 2))
    phi0 ⟨1, one_pos, fun σ h1 h2 y => by
      have h1' : (1 : ℝ) < σ := by exact_mod_cast h1
      rw [phi0_line σ (by linarith)]
      simpa using Real.exp_pos _⟩
    (3 / 2) (by exact_mod_cast (by norm_num : (1:ℝ) < 3 / 2))
    (by exact_mod_cast (by norm_num : (3 / 2 : ℝ) < 2)) (fun _ => 0) (fun x hx => by
      have hf : (fun t : ℝ => Complex.Gamma (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          phi0 (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
          Complex.cpow (x : ℂ) (-(((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I))) = fun _ => 0 := by
        funext t; rw [phi0_line _ (by norm_num)]; ring
      simp only
      rw [hf]
      refine ⟨fun u v => intervalIntegrable_const, ?_⟩
      simp)
  have : (fun _ : ℝ => (0 : ℂ)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ => 0 := Filter.EventuallyEq.rfl
  have hlim := tendsto_nhds_unique (tendsto_const_nhds (x := (0 : ℂ))) key
  simp [phi0] at hlim
