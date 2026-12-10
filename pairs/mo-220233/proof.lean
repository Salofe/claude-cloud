import OMAStatements.S_mo_220233
import Mathlib

namespace OMA.Helpers.ElemAbelian220233

open Matrix

theorem map_injective {F k n : Type*} [Field F] [Field k] [Fintype n] [DecidableEq n]
    (ι : F →+* k) : Function.Injective (GeneralLinearGroup.map (n := n) ι) := by
  intro a b h
  ext i j
  have := congrArg (fun g : GL n k => (g : Matrix n n k) i j) h
  simp only [GeneralLinearGroup.map_apply] at this
  exact ι.injective this

end OMA.Helpers.ElemAbelian220233

open Matrix OMA.Helpers.ElemAbelian220233 in
theorem OMA.solution : type_of% @OMA.S_mo_220233.main := by
  classical
  intro F k n _ _ _ _ _ _ ι G A hA hcomm
  let φ := GeneralLinearGroup.map (n := n) ι
  refine ⟨A.map φ, ?_, ?_, ?_, ?_⟩
  · exact Subgroup.map_le_iff_le_comap.mpr hA
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hcomm x hx y hy).map φ
  · exact Subgroup.comap_map_eq_self_of_injective (map_injective ι) A
  · refine ⟨{P | ∀ a ∈ A, MvPolynomial.eval₂ ι
        (fun ij : n × n => ((φ a : GL n k) : Matrix n n k) ij.1 ij.2) P = 0}, fun x => ?_⟩
    constructor
    · rintro ⟨a, ha, rfl⟩ P hP
      exact hP a ha
    · intro hx
      by_contra hxH
      have hne : ∀ a ∈ A, ∃ ij : n × n, (x : Matrix n n k) ij.1 ij.2 ≠ ι ((a : Matrix n n F) ij.1 ij.2) := by
        intro a ha
        by_contra hall
        push Not at hall
        apply hxH
        refine ⟨a, ha, ?_⟩
        ext i j
        rw [GeneralLinearGroup.map_apply]
        exact (hall (i, j)).symm
      have hfin : (A : Set (GL n F)).Finite := Set.toFinite _
      let S := hfin.toFinset
      let pick : S → n × n := fun a => Classical.choose (hne a.1 (hfin.mem_toFinset.mp a.2))
      let P : MvPolynomial (n × n) F := ∏ a ∈ S.attach,
        (MvPolynomial.X (pick a) - MvPolynomial.C ((a.1 : Matrix n n F) (pick a).1 (pick a).2))
      have hPE : ∀ a ∈ A, MvPolynomial.eval₂ ι
          (fun ij : n × n => ((φ a : GL n k) : Matrix n n k) ij.1 ij.2) P = 0 := by
        intro a ha
        simp only [P, MvPolynomial.eval₂_prod]
        apply Finset.prod_eq_zero (i := ⟨a, hfin.mem_toFinset.mpr ha⟩) (Finset.mem_attach _ _)
        simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C, φ,
          GeneralLinearGroup.map_apply, sub_self]
      have hPx := hx P hPE
      simp only [P, MvPolynomial.eval₂_prod] at hPx
      rw [Finset.prod_eq_zero_iff] at hPx
      obtain ⟨a, -, hza⟩ := hPx
      simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C] at hza
      have hspec := Classical.choose_spec (hne a.1 (hfin.mem_toFinset.mp a.2))
      exact hspec (sub_eq_zero.mp hza)
