import OMAStatements.S_mo_177045

namespace OMA.Helpers

open Matrix

theorem mo177045_span (k l : ℕ) (A : Matrix (Fin l) (Fin l) ℂ) (hA : A.det ≠ 0)
    (I : Fin k ↪ Fin l) :
    Submodule.span ℂ (Set.range (fun i : Fin l => fun j : Fin k => A i (I j))) = ⊤ := by
  by_contra hne
  obtain ⟨φ, hφ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne)
    inferInstance
  let w : Fin k → ℂ := fun j => φ (fun j' => if j = j' then 1 else 0)
  have hrow : ∀ i : Fin l, ∑ j, A i (I j) * w j = 0 := by
    intro i
    have hi : φ (fun j => A i (I j)) = 0 := by
      have : φ (fun j => A i (I j)) ∈ (Submodule.span ℂ (Set.range
          (fun i : Fin l => fun j : Fin k => A i (I j)))).map φ :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, rfl⟩)
      rw [hmap] at this
      exact (Submodule.mem_bot ℂ).mp this
    rw [LinearMap.pi_apply_eq_sum_univ] at hi
    simpa [smul_eq_mul] using hi
  let v : Fin l → ℂ := Function.extend I w 0
  have hv : A *ᵥ v = 0 := by
    funext i
    simp only [mulVec, dotProduct, Pi.zero_apply]
    rw [← hrow i]
    have himg : ∑ m ∈ Finset.univ.map I, A i m * v m = ∑ j, A i (I j) * w j := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro j _
      simp only [v]
      rw [I.injective.extend_apply]
    rw [← himg]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro m _ hm
    have : v m = 0 := by
      simp only [v]
      rw [Function.extend_apply']
      · rfl
      · rintro ⟨j, rfl⟩
        exact hm (Finset.mem_map_of_mem I (Finset.mem_univ j))
    rw [this, mul_zero]
  have hv0 := eq_zero_of_mulVec_eq_zero hA hv
  apply hφ
  apply LinearMap.ext
  intro x
  rw [LinearMap.pi_apply_eq_sum_univ, LinearMap.zero_apply]
  apply Finset.sum_eq_zero
  intro j _
  have : w j = 0 := by
    have := congrFun hv0 (I j)
    simp only [v, Pi.zero_apply] at this
    rwa [I.injective.extend_apply] at this
  simp only [w] at this
  rw [this, smul_zero]

end OMA.Helpers

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_177045.main := by
  intro m n k l _ M R C I hdet
  let rows : Fin l → (Fin k → ℂ) := fun i j => (M.submatrix R C) i (I j)
  have hspan := OMA.Helpers.mo177045_span k l (M.submatrix R C) hdet I
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℂ rows
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hsp' : ⊤ ≤ Submodule.span ℂ (Set.range (rows ∘ a)) := by
    rw [hsp]; exact hspan.ge
  let b := Module.Basis.mk hli hsp'
  have hcard : Fintype.card κ = k := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e : Fin k ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨⟨a ∘ e, ha.comp e.injective⟩, ?_⟩
  have hli' : LinearIndependent ℂ (fun i => (M.submatrix (R ∘ (a ∘ e)) (C ∘ I)) i) := by
    exact hli.comp e e.injective
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det]
  exact linearIndependent_rows_iff_isUnit.mp hli'
