import OMAStatements.S_mo_498316
import Mathlib

/-! The box `[-1,1]^(α×α)` is compact (Tychonoff); closed constraints with the finite
intersection property inside a compact set have a common point. -/

theorem OMA.solution : type_of% @OMA.S_mo_498316.main := by
  intro α ι C hC hfin
  have hbox : {K : α × α → ℝ | ∀ p, K p ∈ Set.Icc (-1 : ℝ) 1} =
      Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1) := by
    ext K; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
  have hc : IsCompact {K : α × α → ℝ | ∀ p, K p ∈ Set.Icc (-1 : ℝ) 1} := by
    rw [hbox]; exact isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨K, hK, hKi⟩ := hc.inter_iInter_nonempty C hC hfin
  exact ⟨K, hK, fun i => Set.mem_iInter.mp hKi i⟩
