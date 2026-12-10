import OMAStatements.S_mo_162210

namespace OMA.Helpers

theorem hilb162210_section {𝕜 B C : Type*} [RCLike 𝕜]
    [NormedAddCommGroup B] [InnerProductSpace 𝕜 B] [CompleteSpace B]
    [NormedAddCommGroup C] [InnerProductSpace 𝕜 C] [CompleteSpace C]
    (q : B →L[𝕜] C) (hq : Function.Surjective q) :
    ∃ s : C →L[𝕜] B, ∀ c, q (s c) = c := by
  have hcl : IsClosed ((q.ker : Submodule 𝕜 B) : Set B) := q.isClosed_ker
  have : CompleteSpace (q.ker : Submodule 𝕜 B) := hcl.completeSpace_coe
  set K : Submodule 𝕜 B := (q.ker : Submodule 𝕜 B)ᗮ
  let q' : K →L[𝕜] C := q.comp K.subtypeL
  have hinj : q'.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h1 : (x : B) ∈ (q.ker : Submodule 𝕜 B) := hx
    have h2 : (x : B) ∈ K := x.2
    have : (x : B) ∈ (q.ker : Submodule 𝕜 B) ⊓ K := ⟨h1, h2⟩
    rw [Submodule.inf_orthogonal_eq_bot] at this
    exact Subtype.ext ((Submodule.mem_bot 𝕜).1 this)
  have hsurj : q'.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    obtain ⟨b, rfl⟩ := hq c
    refine ⟨⟨b - (q.ker : Submodule 𝕜 B).starProjection b,
      Submodule.sub_starProjection_mem_orthogonal b⟩, ?_⟩
    have hm : q ((q.ker : Submodule 𝕜 B).starProjection b) = 0 :=
      LinearMap.mem_ker.1 (Submodule.starProjection_apply_mem (q.ker : Submodule 𝕜 B) b)
    change q (b - _) = q b
    rw [map_sub, hm, sub_zero]
  let e := ContinuousLinearEquiv.ofBijective q' hinj hsurj
  refine ⟨K.subtypeL.comp (e.symm : C →L[𝕜] K), fun c => ?_⟩
  have := ContinuousLinearEquiv.ofBijective_apply_symm_apply q' hinj hsurj c
  exact this

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_162210.main := by
  intro 𝕜 A B C _ _ _ _ _ _ _ _ _ _ i q hi hq hex
  obtain ⟨s, hs⟩ := OMA.Helpers.hilb162210_section q hq
  let f : (A × C) →L[𝕜] B := i.coprod s
  have hf : ∀ z : A × C, f z = i z.1 + s z.2 := fun z => rfl
  have hqf : ∀ z : A × C, q (f z) = z.2 := by
    intro z
    rw [hf, map_add, hs, (hex (i z.1)).2 ⟨z.1, rfl⟩, zero_add]
  have hinj : f.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro z hz
    have h2 : z.2 = 0 := by rw [← hqf z]; exact (congrArg q hz).trans (map_zero q)
    have h1 : i z.1 = 0 := by
      have : f z = 0 := hz
      rw [hf, h2, map_zero, add_zero] at this
      exact this
    have h1' : z.1 = 0 := hi (h1.trans (map_zero i).symm)
    exact Prod.ext h1' h2
  have hsurj : f.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro b
    have hk : q (b - s (q b)) = 0 := by rw [map_sub, hs, sub_self]
    obtain ⟨a, ha⟩ := (hex _).1 hk
    refine ⟨(a, q b), ?_⟩
    change f (a, q b) = b
    rw [hf]
    simp only
    rw [ha, sub_add_cancel]
  refine ⟨ContinuousLinearEquiv.ofBijective f hinj hsurj, fun a => ?_, fun z => ?_⟩
  · change f (a, 0) = i a
    rw [hf, map_zero, add_zero]
  · exact hqf z
