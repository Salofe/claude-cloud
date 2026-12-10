import OMAStatements.S_mo_429060

namespace OMA.Helpers
open OMA.S_mo_429060

theorem dual429060_cont {V : Type*} (K : Complex V) (σ : Face K) :
    @Continuous (simplex σ) (Point K) (simplexTopology σ) (dual K) Subtype.val := by
  have hblock : ∀ s : Face K, @Continuous (block s) (Point K)
      (TopologicalSpace.induced Subtype.val (primal K)) (dual K) Subtype.val := fun s =>
    continuous_iff_coinduced_le.mpr (le_iSup (fun s : Face K => TopologicalSpace.coinduced
      (Subtype.val : block s → Point K) (TopologicalSpace.induced Subtype.val (primal K))) s)
  have hsimp : @Continuous (simplex σ) (Point K) (simplexTopology σ) (primal K) Subtype.val :=
    continuous_iff_coinduced_le.mpr (le_iSup (fun s : Face K => TopologicalSpace.coinduced
      (Subtype.val : simplex s → Point K) (simplexTopology s)) σ)
  let _ : TopologicalSpace (simplex σ) := simplexTopology σ
  have hval : Continuous (fun x : simplex σ => x.val.val) := continuous_induced_dom
  let S : σ.val → Set (simplex σ) := fun v => {x | ∀ w, x.val.val w ≤ x.val.val v.val}
  have hface : ∀ v : σ.val, ({v.val} : Finset V) ∈ K.faces := fun v =>
    K.hered σ.val σ.prop {v.val} (Finset.singleton_nonempty _)
      (Finset.singleton_subset_iff.mpr v.prop)
  let _ : TopologicalSpace (Point K) := dual K
  apply LocallyFinite.continuous (f := S) (locallyFinite_of_finite _)
  · apply Set.iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨hnn, τ, hτ, _⟩ := x.val.prop
    have hne := K.nonempty τ.val τ.prop
    obtain ⟨v0, hv0, hmax⟩ := Finset.exists_max_image τ.val (fun v => x.val.val v) hne
    have hv0σ : v0 ∈ σ.val := by
      by_contra h
      have h0 := x.prop v0 h
      have hp := (hτ v0).mp hv0
      linarith
    refine ⟨⟨v0, hv0σ⟩, fun w => ?_⟩
    by_cases hw : w ∈ τ.val
    · exact hmax w hw
    · have h1 : ¬ 0 < x.val.val w := fun h => hw ((hτ w).mpr h)
      have hp := (hτ v0).mp hv0
      change x.val.val w ≤ x.val.val v0
      linarith
  · intro v
    have : S v = (fun x : simplex σ => x.val.val) ⁻¹' ⋂ w, {y : V → ℝ | y w ≤ y v.val} := by
      ext x
      simp [S]
    rw [this]
    exact IsClosed.preimage hval (isClosed_iInter fun w => isClosed_le (continuous_apply w)
      (continuous_apply v.val))
  · intro v
    rw [continuousOn_iff_continuous_domRestrict]
    let s : Face K := ⟨{v.val}, hface v⟩
    let g : S v → block s := fun x => ⟨x.val.val, by
      intro u hu w
      rw [Finset.mem_singleton] at hu
      subst hu
      exact x.prop w⟩
    have hg : @Continuous (S v) (block s) _ (TopologicalSpace.induced Subtype.val (primal K)) g := by
      apply continuous_induced_rng.mpr
      letI : TopologicalSpace (Point K) := primal K
      exact hsimp.comp continuous_subtype_val
    letI : TopologicalSpace (block s) := TopologicalSpace.induced Subtype.val (primal K)
    exact (hblock s).comp hg

end OMA.Helpers

open OMA.S_mo_429060 OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_429060.main := by
  intro V K
  have h1 : dual K ≤ primal K := iSup_le fun s => coinduced_le_iff_le_induced.mpr le_rfl
  have h2 : primal K ≤ dual K := iSup_le fun σ =>
    continuous_iff_coinduced_le.mp (dual429060_cont K σ)
  exact ⟨@Homeomorph.mk _ _ (dual K) (primal K) (Equiv.refl _)
    (continuous_id_iff_le.mpr h1) (continuous_id_iff_le.mpr h2), fun x => rfl⟩
