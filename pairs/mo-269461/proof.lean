import OMAStatements.S_mo_269461

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_269461.main := by
  intro k _ X _ p
  let 𝒰 : X.OpenCover := X.affineCover.finiteSubcover
  let f : (∐ 𝒰.X) ⟶ X := Sigma.desc 𝒰.f
  refine ⟨∐ 𝒰.X, inferInstance, f ≫ p, f, rfl, ⟨?_⟩⟩
  intro x
  obtain ⟨y, hy⟩ := 𝒰.covers x
  refine ⟨(Sigma.ι 𝒰.X (𝒰.idx x)) y, ?_⟩
  rw [← Scheme.Hom.comp_apply]
  simp only [f, Sigma.ι_desc]
  exact hy
