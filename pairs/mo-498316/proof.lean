import OMAStatements.S_mo_498316
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_498316.main := by
  intro α ι C hC hfin
  have hS : {K : α × α → ℝ | ∀ p, K p ∈ Set.Icc (-1 : ℝ) 1} =
      Set.univ.pi (fun _ => Set.Icc (-1 : ℝ) 1) := by
    ext K; simp only [Set.mem_setOf_eq, Set.mem_univ_pi]
  have hcpt : IsCompact {K : α × α → ℝ | ∀ p, K p ∈ Set.Icc (-1 : ℝ) 1} := by
    rw [hS]; exact isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨K, hK1, hK2⟩ := hcpt.inter_iInter_nonempty C hC hfin
  exact ⟨K, hK1, Set.mem_iInter.mp hK2⟩
