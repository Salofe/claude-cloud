import OMAStatements.S_mo_220233
import Mathlib

namespace OMA.Helpers.Mo220233
open Matrix

theorem map_entry {F k n : Type*} [Field F] [Field k] [Fintype n] [DecidableEq n]
    (ι : F →+* k) (a : GL n F) (i j : n) :
    ((GeneralLinearGroup.map ι a : GL n k) : Matrix n n k) i j = ι ((a : Matrix n n F) i j) := rfl

theorem map_injective {F k n : Type*} [Field F] [Field k] [Fintype n] [DecidableEq n]
    (ι : F →+* k) : Function.Injective (GeneralLinearGroup.map (n := n) ι) := by
  intro a b h
  ext i j
  have := congrArg (fun x : GL n k => (x : Matrix n n k) i j) h
  simp only [map_entry] at this
  exact ι.injective this

end OMA.Helpers.Mo220233

open Matrix OMA.Helpers.Mo220233 in
theorem OMA.solution : type_of% @OMA.S_mo_220233.main := by
  classical
  intro F k n _ _ _ _ _ _ ι G A hA hcomm
  have : Finite A := inferInstance
  have := Fintype.ofFinite A
  refine ⟨A.map (GeneralLinearGroup.map ι), Subgroup.map_le_iff_le_comap.mpr hA, ?_,
    Subgroup.comap_map_eq_self_of_injective (map_injective ι) A, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hcomm x hx y hy).map _
  refine ⟨Set.range (fun σ : A → n × n => ∏ a : A,
    (MvPolynomial.X (σ a) - MvPolynomial.C (((a : GL n F) : Matrix n n F) (σ a).1 (σ a).2))), ?_⟩
  intro x
  have heval : ∀ σ : A → n × n, MvPolynomial.eval₂ ι
      (fun ij : n × n => (x : Matrix n n k) ij.1 ij.2)
      (∏ a : A, (MvPolynomial.X (σ a) -
        MvPolynomial.C (((a : GL n F) : Matrix n n F) (σ a).1 (σ a).2))) =
      ∏ a : A, ((x : Matrix n n k) (σ a).1 (σ a).2 - ι (((a : GL n F) : Matrix n n F) (σ a).1 (σ a).2)) := by
    intro σ
    rw [← MvPolynomial.coe_eval₂Hom, map_prod]
    simp [MvPolynomial.eval₂_sub]
  constructor
  · rintro ⟨a0, ha0, rfl⟩ P ⟨σ, rfl⟩
    rw [heval]
    apply Finset.prod_eq_zero (Finset.mem_univ ⟨a0, ha0⟩)
    rw [map_entry, sub_self]
  · intro h
    by_contra hx
    have hne : ∀ a : A, ∃ ij : n × n,
        (x : Matrix n n k) ij.1 ij.2 ≠ ι (((a : GL n F) : Matrix n n F) ij.1 ij.2) := by
      intro a
      by_contra hall
      push_neg at hall
      apply hx
      refine ⟨a, a.2, ?_⟩
      ext i j
      rw [map_entry]
      exact (hall (i, j)).symm
    choose σ hσ using hne
    have := h _ ⟨σ, rfl⟩
    rw [heval] at this
    exact (Finset.prod_ne_zero_iff.mpr fun a _ => sub_ne_zero.mpr (hσ a)) this
