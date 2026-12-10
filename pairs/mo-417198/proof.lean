import OMAStatements.S_mo_417198

namespace OMA.Helpers

theorem mo417198_covby {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U W : Submodule K V) (h : U ⋖ W) :
    Module.finrank K W = Module.finrank K U + 1 := by
  have hlt := Submodule.finrank_lt_finrank_of_lt h.1
  obtain ⟨x, hxW, hxU⟩ := SetLike.exists_of_lt h.1
  have hx0 : x ≠ 0 := fun e => hxU (e ▸ U.zero_mem)
  let M := U ⊔ K ∙ x
  have hUM : U < M := by
    refine lt_of_le_of_ne le_sup_left fun e => hxU ?_
    rw [e]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  have hMW : M ≤ W := sup_le h.1.le ((Submodule.span_singleton_le_iff_mem x W).mpr hxW)
  have hM : Module.finrank K M ≤ Module.finrank K U + 1 := by
    have := Submodule.finrank_add_le_finrank_add_finrank U (K ∙ x)
    rwa [finrank_span_singleton hx0] at this
  rcases hMW.lt_or_eq with hlt2 | heq
  · exact absurd hlt2 (h.2 hUM)
  · rw [← heq]
    have := Submodule.finrank_lt_finrank_of_lt hUM
    omega

theorem mo417198_part1 (K : Type) [Field K] [Finite K] (n : ℕ) :
    Finite (Submodule K (Fin n → K)) ∧
    Module.finrank K (↥(⊥ : Submodule K (Fin n → K))) = 0 ∧
    Module.finrank K (↥(⊤ : Submodule K (Fin n → K))) = n ∧
    (∀ U V : Submodule K (Fin n → K), U < V →
      Module.finrank K U < Module.finrank K V) ∧
    (∀ U V : Submodule K (Fin n → K), U ⋖ V →
      Module.finrank K V = Module.finrank K U + 1) := by
  refine ⟨?_, finrank_bot K _, ?_, fun U V h => Submodule.finrank_lt_finrank_of_lt h,
    fun U V h => mo417198_covby U V h⟩
  · exact Finite.of_injective (fun U : Submodule K (Fin n → K) => (U : Set (Fin n → K)))
      SetLike.coe_injective
  · rw [finrank_top, Module.finrank_fin_fun]

theorem mo417198_part2 (K : Type) [Field K] (n i : ℕ) (U : Submodule K (Fin n → K))
    (h : Module.finrank K U + i = n) :
    Nonempty (↥(Set.Ici U) ≃o Submodule K (Fin i → K)) := by
  have hq : Module.finrank K ((Fin n → K) ⧸ U) = Module.finrank K (Fin i → K) := by
    have := U.finrank_quotient_add_finrank
    rw [Module.finrank_fin_fun] at this ⊢
    omega
  let e : ((Fin n → K) ⧸ U) ≃ₗ[K] (Fin i → K) := LinearEquiv.ofFinrankEq _ _ hq
  exact ⟨(Submodule.comapMkQRelIso U).symm.trans (Submodule.orderIsoMapComap e)⟩

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_417198.main := by
  intro K _ _
  exact ⟨OMA.Helpers.mo417198_part1 K, fun n i U h => OMA.Helpers.mo417198_part2 K n i U h⟩
