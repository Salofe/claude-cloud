import OMAStatements.S_mo_383283

open Set Filter OMA.S_mo_383283

namespace OMA.Helpers

theorem interp383283_push {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] (i : F →L[ℂ] E) (i' : F' →L[ℂ] E')
    (L : E →L[ℂ] E') (M : F →L[ℂ] F') (hLM : ∀ y, L (i y) = i' (M y)) (θ : ℝ) (x : E)
    (hx : x ∈ interpolation i θ) : L x ∈ interpolation i' θ := by
  obtain ⟨f, g, hfc, hfd, ⟨C, hC, hfb⟩, hgc, ⟨D, hD, hgb⟩, hbd, hf0, hg0, hθ⟩ := hx
  refine ⟨fun z => L (f z), fun t => M (g t), L.continuous.comp_continuousOn hfc,
    L.differentiable.comp_differentiableOn hfd,
    ⟨‖L‖ * C, by positivity, fun z hz => ?_⟩, M.continuous.comp hgc,
    ⟨‖M‖ * D, by positivity, fun t => ?_⟩, fun t => by simp only [hbd, hLM], ?_, ?_, by
      simp only [hθ]⟩
  · exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hfb z hz) (norm_nonneg _))
  · exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hgb t) (norm_nonneg _))
  · have := (L.continuous.tendsto 0).comp hf0
    rw [map_zero] at this
    exact this
  · have := (M.continuous.tendsto 0).comp hg0
    rw [map_zero] at this
    exact this

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_383283.main := by
  intro E F _ _ _ _ _ _ i hi X P Q hPX hPid hPQ θ _ _
  have hQ : ∀ y, Q y ∈ X.comap i.toLinearMap := by
    intro y
    show i (Q y) ∈ X
    rw [← hPQ]; exact hPX _
  ext x
  constructor
  · rintro ⟨x', hx', rfl⟩
    refine ⟨x'.2, ?_⟩
    exact OMA.Helpers.interp383283_push (intersectionInclusion i X) i X.subtypeL
      (X.comap i.toLinearMap).subtypeL (fun y => rfl) θ x' hx'
  · rintro ⟨hxX, hx⟩
    have h := OMA.Helpers.interp383283_push i (intersectionInclusion i X)
      (P.codRestrict X hPX) (Q.codRestrict (X.comap i.toLinearMap) hQ)
      (fun y => Subtype.ext (hPQ y)) θ x hx
    refine ⟨_, h, ?_⟩
    show P x = x
    exact hPid x hxX
