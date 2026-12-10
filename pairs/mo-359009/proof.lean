import OMAStatements.S_mo_359009

namespace OMA.Helpers

theorem mo359009_A {H K : Type*} [AddCommGroup H] [Module ℝ H] [AddCommGroup K] [Module ℝ K]
    (p : H →ₗ[ℝ] K) (fiber : H)
    (h1 : Function.Exact p.dualMap ((Module.Dual.eval ℝ H) fiber)) :
    fiber = 0 ↔ Function.Surjective p.dualMap := by
  constructor
  · intro hf φ
    have : (Module.Dual.eval ℝ H) fiber φ = 0 := by simp [hf]
    exact (h1 φ).mp this
  · intro hs
    rw [← Module.forall_dual_apply_eq_zero_iff ℝ fiber]
    intro φ
    have := (h1 φ).mpr (hs φ)
    simpa using this

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_359009.main := by
  intro H K X _ _ _ _ _ _ p fiber psi h1 h2
  have hA := OMA.Helpers.mo359009_A p fiber h1
  refine ⟨hA, ?_, ?_⟩
  · rw [← hA]
    constructor
    · intro hf hpsi
      have := (h2 1).mp hpsi
      obtain ⟨φ, hφ⟩ := this
      simp [hf] at hφ
    · intro hpsi
      by_contra hf
      obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℝ H, φ fiber ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hf ((Module.forall_dual_apply_eq_zero_iff ℝ fiber).mp hall)
      apply hpsi
      apply (h2 1).mpr
      refine ⟨(φ fiber)⁻¹ • φ, ?_⟩
      simp [hφ]
  · rw [hA, LinearMap.dualMap_surjective_iff]
