import OMAStatements.S_mo_198088
import Mathlib

/-! Part 1 unfolds the recursive definition of `invert` at index `i` (the `j = i` term of the sum is
`(i+1) w_i`). Part 2: `invert` commutes with `ℚ`-algebra maps, so evaluating `image` at `w` and
evaluating `w` at `w_k^(k+1)` both give `invert` of the same sequence; induction on `r` with
`comp_aeval` finishes. -/

namespace OMA.Helpers.MO198088

open OMA.S_mo_198088 Finset

variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem invert_spec (g : ℕ → A) (i : ℕ) :
    (∑ j ∈ (range (i+1)).filter (fun j => (j+1) ∣ (i+1)),
        ((j+1 : ℕ) : A) * invert g j ^ ((i+1)/(j+1))) = g i := by
  rw [sum_filter, sum_range_succ, if_pos (dvd_refl _), Nat.div_self (Nat.succ_pos i), pow_one]
  have hsum : (∑ j ∈ range i, if (j+1) ∣ (i+1) then ((j+1 : ℕ) : A) * invert g j ^ ((i+1)/(j+1))
      else 0) = ∑ j ∈ (range i).attach,
        if (j.val+1) ∣ (i+1) then ((j.val+1 : ℕ) : A) * invert g j.val ^ ((i+1)/(j.val+1))
        else 0 := by
    rw [← sum_attach]
  rw [hsum]
  conv_lhs => rw [show invert g i = algebraMap ℚ A ((↑(i+1) : ℚ)⁻¹) *
    (g i - ∑ j ∈ (range i).attach,
      if (j.val+1) ∣ (i+1) then (↑(j.val+1) : A) * invert g j.val ^ ((i+1)/(j.val+1))
      else 0) by rw [invert]]
  have hc : ((i+1 : ℕ) : A) * algebraMap ℚ A ((↑(i+1) : ℚ)⁻¹) = 1 := by
    rw [← map_natCast (algebraMap ℚ A), ← map_mul, mul_inv_cancel₀ (by positivity), map_one]
  push_cast at hc ⊢
  linear_combination (g i - ∑ j ∈ (range i).attach,
      if (j.val+1) ∣ (i+1) then ((j.val : A) + 1) * invert g j.val ^ ((i+1)/(j.val+1))
      else 0) * hc

theorem invert_map {B : Type*} [CommRing B] [Algebra ℚ B] (φ : A →ₐ[ℚ] B) (g : ℕ → A) :
    ∀ i, φ (invert g i) = invert (fun k => φ (g k)) i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [invert, invert, map_mul, AlgHom.commutes, map_sub, map_sum]
    congr 2
    apply sum_congr rfl
    intro j _
    have hj : j.val < i := mem_range.mp j.2
    split_ifs
    · rw [map_mul, map_pow, map_natCast, ih j.val hj]
    · simp

end OMA.Helpers.MO198088

open OMA.S_mo_198088 OMA.Helpers.MO198088 in
theorem OMA.solution : type_of% @OMA.S_mo_198088.main := by
  refine ⟨fun m i => invert_spec _ i, ?_⟩
  intro m n
  -- φ: substitute X_k ↦ w_k^(k+1)
  set φ : Poly m →ₐ[ℚ] Poly m := MvPolynomial.aeval (fun k : Fin m => w m k.val ^ (k.val+1)) with hφ
  have hw : ∀ j, MvPolynomial.aeval (fun k : Fin m => w m k.val) (image m j) = φ (w m j) := by
    intro j
    show MvPolynomial.aeval (fun k : Fin m => w m k.val)
        (invert (fun i => ∑ k : Fin m, MvPolynomial.X k ^ ((k.val+1)*(i+1))) j) =
      φ (invert (fun i => ∑ k : Fin m, MvPolynomial.X k ^ (i+1)) j)
    rw [invert_map, invert_map]
    congr 1
    funext i
    simp only [hφ, map_sum, map_pow, MvPolynomial.aeval_X, ← pow_mul]
  have base : MvPolynomial.aeval (fun k : Fin m => w m k.val) (formula m n 0) =
      φ (w m n ^ (n+1)) := by
    simp only [formula, map_pow, hw]
  intro r
  induction r with
  | zero => simpa using base
  | succ r ih =>
    have key : ∀ P : Poly m,
        MvPolynomial.aeval (fun k : Fin m => w m k.val)
          (MvPolynomial.aeval (fun k : Fin m => image m k.val) P) =
        φ (MvPolynomial.aeval (fun k : Fin m => w m k.val) P) := by
      intro P
      have h1 := congrArg (fun F : Poly m →ₐ[ℚ] Poly m => F P)
        (MvPolynomial.comp_aeval (R := ℚ) (fun k : Fin m => image m k.val)
          (MvPolynomial.aeval (fun k : Fin m => w m k.val)))
      have h2 := congrArg (fun F : Poly m →ₐ[ℚ] Poly m => F P)
        (MvPolynomial.comp_aeval (R := ℚ) (fun k : Fin m => w m k.val) φ)
      simp only [AlgHom.comp_apply] at h1 h2
      rw [h1, h2]
      congr 2
      funext k
      exact hw k.val
    show MvPolynomial.aeval (fun k : Fin m => w m k.val)
        (MvPolynomial.aeval (fun k : Fin m => image m k.val) (formula m n r)) = _
    rw [key, ih]
    exact (Function.iterate_succ_apply' _ _ _).symm
