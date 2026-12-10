import OMAStatements.S_mo_293640
import Mathlib

/-!
Proof of the statement for MathOverflow 293640 (contraction by the group algebra of `S₃`).

Writing `contraction f a h = ∑ k, f k * a (k h)` and `(f g) k = ∑_{x y = k} f x g y`, both
`contraction (f g) a h` and `contraction g (contraction f a) h` equal
`∑ x, ∑ y, f x g y a (x y h)`, so contraction reverses multiplication. For the other order take
`f = δ_σ`, `g = δ_τ` with `σ = (0 1)`, `τ = (1 2)` and `a` the indicator of `σ τ`: at `h = 1`
the first side is `a (σ τ) = 1` and the second is `a (τ σ) = 0`, because `σ τ ≠ τ σ`.
-/

open scoped MonoidAlgebra

namespace OMA.Helpers

open OMA.S_mo_293640

theorem contr_eq293640 (f : ℚ[G]) (a : G → ℚ) (h : G) :
    contraction f a h = ∑ k : G, f.coeff k * a (k * h) := by
  unfold contraction
  rw [Finsupp.sum_fintype]
  intro k; simp

theorem coeff_mul293640 (f g : ℚ[G]) (k : G) :
    (f * g).coeff k = ∑ x : G, ∑ y : G, if x * y = k then f.coeff x * g.coeff y else 0 := by
  classical
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum_fintype]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finsupp.sum_fintype]
    intro y; simp
  · intro x; simp

theorem part1_293640 (f g : ℚ[G]) (a : G → ℚ) :
    contraction (f * g) a = contraction g (contraction f a) := by
  classical
  funext h
  have lhs : contraction (f * g) a h = ∑ x : G, ∑ y : G, f.coeff x * g.coeff y * a (x * y * h) := by
    rw [contr_eq293640]
    simp only [coeff_mul293640, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (x * y)]
    · simp
    · intro k _ hk
      rw [if_neg (Ne.symm hk), zero_mul]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have rhs : contraction g (contraction f a) h =
      ∑ x : G, ∑ y : G, f.coeff x * g.coeff y * a (x * y * h) := by
    rw [contr_eq293640]
    simp only [contr_eq293640, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [mul_assoc x y h]
    ring
  rw [lhs, rhs]

theorem single293640 (σ : G) (a : G → ℚ) (h : G) :
    contraction (MonoidAlgebra.single σ 1) a h = a (σ * h) := by
  classical
  rw [contr_eq293640, Finset.sum_eq_single σ]
  · simp [MonoidAlgebra.coeff_single]
  · intro k _ hk
    simp [MonoidAlgebra.coeff_single, Finsupp.single_apply, Ne.symm hk]
  · intro h'; exact absurd (Finset.mem_univ _) h'

end OMA.Helpers

open OMA.Helpers OMA.S_mo_293640 in
theorem OMA.solution : type_of% @OMA.S_mo_293640.main := by
  classical
  refine ⟨part1_293640, ?_⟩
  set σ : G := Equiv.swap 0 1
  set τ : G := Equiv.swap 1 2
  refine ⟨MonoidAlgebra.single σ 1, MonoidAlgebra.single τ 1,
    fun k => if k = σ * τ then 1 else 0, fun hEq => ?_⟩
  have h1 := congrFun hEq 1
  rw [MonoidAlgebra.single_mul_single, one_mul, single293640, single293640, single293640] at h1
  have hne : τ * (σ * 1) ≠ σ * τ := by decide
  simp only [mul_one, if_true] at h1
  rw [if_neg (by simpa using hne)] at h1
  norm_num at h1
