import OMAStatements.S_mo_332079
import Mathlib

/-!
Proof for mo-332079. The space of curve forms is a product of a coordinate space of
dimension (d+1) choose 2 and the kernel of the evaluation map on polynomials of degree
below b at the points of s. By Lagrange interpolation that map is onto when s has at most
b points, and by the root bound it is injective otherwise, so the kernel has dimension
b - |s|. The projective count then follows from Projectivization.card''.
-/

namespace OMA.Helpers
open Polynomial OMA.S_mo_332079

theorem offLine332079_card (d : ℕ) : Nat.card (OffLine d) = (d + 1).choose 2 := by
  rw [Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => d - j) d]
  have h1 : (∑ j ∈ Finset.range (d + 1), (d - j)) = ∑ j ∈ Finset.range d, (d - j) := by
    rw [Finset.sum_range_succ]; simp
  have h2 := Finset.sum_range_reflect (fun j => j) (d + 1)
  simp only [Nat.add_sub_cancel] at h2
  rw [← h1, h2, Finset.sum_range_id, Nat.choose_two_right]

theorem ker332079_finrank (K : Type) [Field K] (s : Finset K) (b : ℕ) :
    Module.finrank K (LinearMap.ker (evalPoints K s b)) = b - s.card := by
  classical
  have hdim : Module.finrank K (degreeLT K b) = b := by
    rw [(degreeLTEquiv K b).finrank_eq]; simp
  have hrn := LinearMap.finrank_range_add_finrank_ker (evalPoints K s b)
  rw [hdim] at hrn
  by_cases hs : s.card ≤ b
  · have hsurj : LinearMap.range (evalPoints K s b) = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro w
      let r : K → K := fun x => if h : x ∈ s then w ⟨x, h⟩ else 0
      have hinj : Set.InjOn (id : K → K) (s : Set K) := Set.injOn_id _
      refine ⟨⟨Lagrange.interpolate s id r, ?_⟩, ?_⟩
      · rw [mem_degreeLT]
        exact lt_of_lt_of_le (Lagrange.degree_interpolate_lt r hinj) (by exact_mod_cast hs)
      · funext x
        simp only [evalPoints, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.subtype_apply,
          leval_apply]
        have := Lagrange.eval_interpolate_at_node r hinj x.2
        simp only [id] at this
        rw [this]
        simp [r]
    rw [hsurj, finrank_top] at hrn
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn
    omega
  · have hker : LinearMap.ker (evalPoints K s b) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro p hp
      apply Subtype.ext
      have hdeg : p.val.degree < s.card := by
        have := mem_degreeLT.mp p.2
        exact lt_of_lt_of_le this (by exact_mod_cast (by omega : b ≤ s.card))
      apply eq_zero_of_degree_lt_of_eval_finset_eq_zero s hdeg
      intro x hx
      have := congrFun hp ⟨x, hx⟩
      simpa [evalPoints] using this
    rw [hker, finrank_bot]
    omega

end OMA.Helpers

open OMA.Helpers OMA.S_mo_332079 in
theorem OMA.solution : type_of% @OMA.S_mo_332079.main := by
  intro K _ _ d s infinity
  rw [Projectivization.card'']
  congr 2
  have : Fintype K := Fintype.ofFinite K
  rw [Nat.card_prod, Nat.card_fun, offLine332079_card,
    Module.natCard_eq_pow_finrank (K := K)
      (V := LinearMap.ker (evalPoints K s (d + 1 - infinity.toNat))),
    ker332079_finrank, ← pow_add]
  congr 2
  omega
