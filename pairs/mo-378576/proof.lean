import OMAStatements.S_mo_378576

namespace OMA.Helpers
open OMA.S_mo_378576

theorem morse378576_small (c : ℝ) (hc : ∀ u : ℝ, |c| < 1 / (1 + u ^ 2)) : c = 0 := by
  by_contra h
  have hpos : 0 < |c| := abs_pos.mpr h
  have h1 := hc (1 / |c|)
  have hq : 1 / (1 + (1 / |c|) ^ 2) = |c| ^ 2 / (|c| ^ 2 + 1) := by
    field_simp
  rw [hq, lt_div_iff₀ (by positivity)] at h1
  nlinarith [sq_nonneg (|c| - 1)]

end OMA.Helpers

open OMA.S_mo_378576 OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_378576.main := by
  refine ⟨?_, fun p => 1 / (1 + p.1 ^ 2), ?_, fun p => by positivity, ?_⟩
  · apply Topology.IsClosedEmbedding.isProperMap
    apply Function.LeftInverse.isClosedEmbedding
      (f := fun y : (ℝ × ℝ) × (ℝ × ℝ) => (y.1.1 - y.2.1, y.2))
    · intro q
      simp [OMA.S_mo_378576.translate]
    · fun_prop
    · unfold OMA.S_mo_378576.translate
      fun_prop
  · exact continuous_const.div (by fun_prop) (fun p => by positivity)
  · rintro ⟨f, _, hinv, hM, hε⟩
    have hf0 : f = fun _ => 0 := by
      funext p
      apply morse378576_small
      intro u
      have h := hε (OMA.S_mo_378576.translate (u - p.1) p)
      rw [hinv] at h
      simpa [OMA.S_mo_378576.translate] using h
    subst hf0
    have h := hM 0 (by simp) (0, 1)
    simp at h
