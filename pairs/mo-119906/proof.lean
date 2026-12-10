import OMAStatements.S_mo_119906

namespace OMA.Helpers

theorem ballTree119906_normed (K : Type*) [NormedAddCommGroup K] (x y : K) :
    OMA.S_mo_119906.SameBallTreeOrbit K x y := by
  refine ⟨Equiv.addRight (y - x), by simp, ?_, ?_⟩
  · intro c r
    ext z
    simp only [Set.mem_image, Metric.mem_closedBall, Equiv.coe_addRight]
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [dist_eq_norm] using hw
    · intro hz
      refine ⟨z - (y - x), ?_, by abel⟩
      have : z - (y - x) - c = z - (c + (y - x)) := by abel
      rw [dist_eq_norm] at hz ⊢
      rw [this]; exact hz
  · intro A B
    exact Set.image_subset_image_iff (Equiv.injective _)

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_119906.main :=
  ⟨fun K _ x y => OMA.Helpers.ballTree119906_normed K x y,
   fun p _ x y _ _ => OMA.Helpers.ballTree119906_normed (PadicComplex p) x y⟩
