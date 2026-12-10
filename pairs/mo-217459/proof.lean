import OMAStatements.S_mo_217459
import Mathlib

/-!
Proof idea: with s = sum d, q = sum d^2, D = prod d and 2 * (sum over i <= j of d_i d_j) = s^2 + q,
the difference c1sq - 2 c2 is (n + 1 - q) * D (using 2 * choose (n+1) 2 = (n+1) n). As D > 0,
c1sq > 2 c2 iff q < n + 1. All d_i = 1 gives q = n - 2; a single d_j >= 2 gives q >= n + 1.
-/

namespace OMA.Helpers

theorem upper_pairs_double_ci {m : ℕ} (x : Fin m → ℤ) :
    2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i ≤ j), x i * x j =
      (∑ i, x i) ^ 2 + ∑ i, x i ^ 2 := by
  have hS : ∀ i, ∑ j ∈ Finset.univ.filter (fun j => i ≤ j), x i * x j =
      ∑ j, if i ≤ j then x i * x j else 0 := fun i => Finset.sum_filter _ _
  simp_rw [hS]
  have hswap : ∑ i : Fin m, ∑ j : Fin m, (if i ≤ j then x i * x j else 0) =
      ∑ i : Fin m, ∑ j : Fin m, (if j ≤ i then x i * x j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hpt : ∀ i j : Fin m, ((if i ≤ j then x i * x j else 0) + (if j ≤ i then x i * x j else 0)) =
      x i * x j + (if i = j then x i * x j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · have h1 : ¬ j ≤ i := not_le.mpr h
      have h2 : i ≠ j := ne_of_lt h
      simp [le_of_lt h, h1, h2]
    · subst h; simp
    · have h1 : ¬ i ≤ j := not_le.mpr h
      have h2 : i ≠ j := ne_of_gt h
      simp [le_of_lt h, h1, h2]
  have hsq : (∑ i, x i) ^ 2 = ∑ i, ∑ j, x i * x j := by
    rw [sq, Finset.sum_mul_sum]
  have hdiag : ∑ i : Fin m, ∑ j : Fin m, (if i = j then x i * x j else 0) = ∑ i, x i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq]; simp [sq]
  calc 2 * ∑ i : Fin m, ∑ j : Fin m, (if i ≤ j then x i * x j else 0)
      = ∑ i : Fin m, ∑ j : Fin m, (if i ≤ j then x i * x j else 0) +
        ∑ i : Fin m, ∑ j : Fin m, (if j ≤ i then x i * x j else 0) := by rw [← hswap]; ring
    _ = ∑ i : Fin m, ∑ j : Fin m, (x i * x j + (if i = j then x i * x j else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => hpt i j
    _ = (∑ i, x i) ^ 2 + ∑ i, x i ^ 2 := by
        simp_rw [Finset.sum_add_distrib]; rw [hsq, hdiag]

theorem choose_two_succ_mul_two_ci (n : ℕ) : (((n + 1).choose 2 : ℕ) : ℤ) * 2 = ((n : ℤ) + 1) * n := by
  have h : (n + 1).choose 2 * 2 = (n + 1) * n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_mul, ih]; ring
  exact_mod_cast h

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_217459.main := by
  intro n d hn hd
  set x : Fin (n - 2) → ℤ := fun i => (d i : ℤ) with hx
  have hpair := OMA.Helpers.upper_pairs_double_ci x
  have hch := OMA.Helpers.choose_two_succ_mul_two_ci n
  have hD : 0 < ∏ i, (d i : ℤ) := Finset.prod_pos fun i _ => by have := hd i; positivity
  have key : OMA.S_mo_217459.c1sq n d - 2 * OMA.S_mo_217459.c2 n d =
      ((n : ℤ) + 1 - ∑ i, (d i : ℤ) ^ 2) * ∏ i, (d i : ℤ) := by
    simp only [OMA.S_mo_217459.c1sq, OMA.S_mo_217459.c2]
    simp only [hx] at hpair
    linear_combination (-(∏ i, (d i : ℤ))) * hpair - (∏ i, (d i : ℤ)) * hch
  refine ⟨key, ?_⟩
  have hiff : 2 * OMA.S_mo_217459.c2 n d < OMA.S_mo_217459.c1sq n d ↔
      ∑ i, (d i : ℤ) ^ 2 < (n : ℤ) + 1 := by
    constructor
    · intro h
      have h0 : 0 < ((n : ℤ) + 1 - ∑ i, (d i : ℤ) ^ 2) * ∏ i, (d i : ℤ) := by linarith
      have := (pos_iff_pos_of_mul_pos h0).mpr hD
      linarith
    · intro h
      have h0 : 0 < ((n : ℤ) + 1 - ∑ i, (d i : ℤ) ^ 2) * ∏ i, (d i : ℤ) :=
        mul_pos (by linarith) hD
      linarith
  rw [hiff]
  have hcard : ((Finset.univ : Finset (Fin (n - 2))).card : ℤ) = (n : ℤ) - 2 := by
    rw [Finset.card_univ, Fintype.card_fin]; push_cast [Nat.cast_sub hn]; ring
  constructor
  · intro h j
    by_contra hj
    have hj2 : 2 ≤ d j := by have := hd j; omega
    have hle : ∑ i, ((1 : ℤ) + if i = j then 3 else 0) ≤ ∑ i, (d i : ℤ) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hij : i = j
      · subst hij
        have : (2 : ℤ) ≤ d i := by exact_mod_cast hj2
        simp; nlinarith
      · have : (1 : ℤ) ≤ d i := by exact_mod_cast hd i
        simp [hij]; nlinarith
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hle
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mem_univ, if_true] at hle
    rw [hcard] at hle
    linarith
  · intro h
    have hsum : ∑ i, (d i : ℤ) ^ 2 = ∑ _i : Fin (n - 2), (1 : ℤ) :=
      Finset.sum_congr rfl fun i _ => by rw [h i]; simp
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    linarith
