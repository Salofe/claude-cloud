import OMAStatements.S_mo_82866

namespace OMA.Helpers

open OMA.S_mo_82866

/-- The Hodge star of the product metric on covectors. -/
noncomputable def mo82866Star (b : Cov) : Cov := (-(b (0, 1))) • dx + (b (1, 0)) • dy

theorem mo82866_exists : IsProductStar mo82866Star := by
  intro a b
  simp only [wedge, pairing, mo82866Star, dx, dy, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul]
  ring

theorem mo82866_ne (s : Cov → Cov) (hs : IsProductStar s) : s dy ≠ dx := by
  intro h
  have h1 := hs dy dy
  rw [h] at h1
  simp only [wedge, pairing, dx, dy, LinearMap.fst_apply, LinearMap.snd_apply] at h1
  norm_num at h1

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_82866.main :=
  ⟨⟨OMA.Helpers.mo82866Star, OMA.Helpers.mo82866_exists⟩, OMA.Helpers.mo82866_ne⟩
