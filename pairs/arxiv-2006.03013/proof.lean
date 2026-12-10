import OMAStatements.S_arxiv_2006_03013
import Mathlib

open OMA.S_arxiv_2006_03013 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_03013.main := by
  intro H M _ _ _ e he
  set e₀ : (rightMul e).range := ⟨e, ⟨1, one_mul e⟩⟩ with he₀
  have hmem : ∀ g : (rightMul e).range →ₗ[H] M, g e₀ ∈ idemImage (M := M) e := by
    intro g
    refine ⟨g e₀, ?_⟩
    show e • g e₀ = g e₀
    rw [← map_smul]
    congr 1
    apply Subtype.ext
    show e * e = e
    exact he
  let F0 : ((rightMul e).range →ₗ[H] M) →+ idemImage (M := M) e :=
    { toFun := fun g => ⟨g e₀, hmem g⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let F := F0.toIntLinearMap
  have hF : ∀ g, (F g).val = g e₀ := fun _ => rfl
  have hinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have h0 : g e₀ = 0 := by rw [← hF, hg]; rfl
    apply LinearMap.ext
    intro y
    obtain ⟨h, hy⟩ := y.2
    have : y = h • e₀ := by
      apply Subtype.ext
      rw [← hy]
      rfl
    rw [this, map_smul, h0, smul_zero, LinearMap.zero_apply]
  have hsurj : Function.Surjective F := by
    rintro ⟨m', ⟨m, hm⟩⟩
    refine ⟨(LinearMap.toSpanSingleton H M m').comp (Submodule.subtype _), ?_⟩
    apply Subtype.ext
    rw [hF]
    show e • m' = m'
    have hm' : e • m = m' := hm
    rw [← hm', smul_smul, he]
  exact ⟨LinearEquiv.ofBijective F ⟨hinj, hsurj⟩, fun g => rfl⟩
