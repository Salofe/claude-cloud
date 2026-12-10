import OMAStatements.S_mo_272593
import Mathlib

/-! Each clause is direct algebra: minors vanish in the quotient; generators of `relations` are
linear forms; rank-one charts are read off a pivot row or column; the Jacobian is lower
triangular with determinant `-(qs)³`. -/

namespace OMA.Helpers

open MvPolynomial OMA.S_mo_272593

theorem flop272593_cone : cone entries := by
  intro a b c d
  simp only [entries, ← map_mul]
  rw [Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨a, b, c, d, rfl⟩

theorem flop272593_eval {R : Type} [CommRing R] (x : Mat R) (u : I → R) (a b c : I) :
    eval u (rel x a b c) = x a c * u b - x b c * u a := by
  simp [rel]

theorem flop272593_chart {R : Type} [CommRing R] (x : Mat R) (i : I) (u : I → R) (hi : u i = 1) :
    ((cone x ∧ inc x u) ↔ ∃! v : I → R, ∀ a c, x a c = u a * v c) := by
  constructor
  · rintro ⟨_, hinc⟩
    refine ⟨fun c => x i c, fun a c => ?_, fun v hv => funext fun c => ?_⟩
    · have := hinc a i c; rw [hi, mul_one] at this; rw [this, mul_comm]
    · rw [hv i c, hi, one_mul]
  · rintro ⟨v, hv, -⟩
    refine ⟨fun a b c d => ?_, fun a b c => ?_⟩
    · rw [hv a c, hv b d, hv a d, hv b c]; ring
    · rw [hv a c, hv b c]; ring

theorem flop272593_main : cone entries ∧ ∀ (R : Type) [CommRing R], ∀ x : Mat R,
  (∀ a b c, (rel x a b c).IsHomogeneous 1) ∧
  (∀ u, relations x ≤ RingHom.ker (eval u) ↔ inc x u) ∧
  (cone x ↔ cone (fun i j => x j i)) ∧
  (∀ i (u : I → R), u i = 1 → ((cone x ∧ inc x u) ↔ ∃! v : I → R, ∀ a c, x a c = u a * v c)) ∧
  (∀ i j, cone x → IsUnit (x i j) → ∃! u : I → R, u i = 1 ∧ inc x u) ∧
  (∀ i j k u, u k = 1 → inc x u → IsUnit (x i j) → IsUnit (u i)) ∧
  (∀ u : I → R, inc (fun _ _ => (0:R)) u) ∧
  (∀ (s q t : R) (v : I → R), s*q=1 → (jac s q t v).det = -1) ∧
  (∀ i j u w, u i = 1 → w j = 1 → inc x u → inc (fun a b => x b a) w → ∀ k l,
    x k l = x i j * (u k * w l)) := by
  refine ⟨flop272593_cone, fun R _ x => ⟨?_, ?_, ?_, flop272593_chart x, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a b c
    exact (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
  · intro u
    constructor
    · intro h a b c
      have := h (Ideal.subset_span ⟨a, b, c, rfl⟩)
      rw [RingHom.mem_ker, flop272593_eval, sub_eq_zero] at this
      exact this
    · intro h
      rw [relations, Ideal.span_le]
      rintro p ⟨a, b, c, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, flop272593_eval, h a b c, sub_self]
  · constructor
    · intro h a b c d; have := h c d a b; rw [this]; ring
    · intro h a b c d; have := h c d a b; simp only at this; linear_combination this
  · intro i j hc hu
    obtain ⟨w, hw⟩ := hu
    refine ⟨fun a => x a j * ↑w⁻¹, ⟨?_, fun a b c => ?_⟩, fun u' ⟨hu'1, hu'2⟩ => funext fun a => ?_⟩
    · simp only; rw [← hw, Units.mul_inv]
    · have := hc a b c j
      linear_combination (↑w⁻¹ : R) * this
    · have := hu'2 a i j
      rw [hu'1, mul_one, ← hw] at this
      rw [this, mul_comm (↑w : R), mul_assoc, Units.mul_inv, mul_one]
  · intro i j k u hk hinc hu
    have := hinc i k j
    rw [hk, mul_one] at this
    rw [this] at hu
    exact isUnit_of_mul_isUnit_right hu
  · intro u a b c; simp
  · intro s q t v hsq
    rw [jac, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero]
    linear_combination ((s*q)^2 + s*q + 1) * hsq
  · intro i j u w hu hw hinc hinct k l
    have h1 := hinc k i l
    have h2 := hinct l j i
    simp only at h2
    rw [hu, mul_one] at h1
    rw [hw, mul_one] at h2
    rw [h1, h2]; ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_272593.main := OMA.Helpers.flop272593_main
