import OMAStatements.S_mo_114015
import Mathlib

/-!
Proof idea. coxeterOp (m+1) F = coxeterOp m (d_m F); for F = f(y_{m+1}) the inner operators never
move coordinate m+1, so it can be frozen and the induction hypothesis applies to the function
t -> (f(x_{m+1}) - f t)/(t - x_{m+1}). The resulting sums are matched with the partial-fraction
identity sum_k 1/prod_{j != k}(x_k - x_j) = 0 (Lagrange.coeff_eq_sum with P = 1).
-/

namespace OMA.Helpers
open OMA.S_mo_114015

theorem mo114015_rec (m : ℕ) (F : (ℕ → ℚ) → ℚ) :
    coxeterOp (m + 1) F = coxeterOp m (divDiff m F) := by
  unfold coxeterOp
  rw [List.range_succ, List.foldr_append]
  rfl

theorem mo114015_freeze (m : ℕ) : ∀ (F F' : (ℕ → ℚ) → ℚ) (N : ℕ) (c : ℚ), m < N →
    (∀ y : ℕ → ℚ, y N = c → F y = F' y) →
    ∀ y : ℕ → ℚ, y N = c → coxeterOp m F y = coxeterOp m F' y := by
  induction m with
  | zero =>
    intro F F' N c _ h y hy
    simpa [coxeterOp] using h y hy
  | succ m ih =>
    intro F F' N c hN h y hy
    rw [mo114015_rec, mo114015_rec]
    refine ih _ _ N c (by omega) (fun z hz => ?_) y hy
    unfold divDiff
    have hs : (z ∘ Equiv.swap m (m + 1)) N = c := by
      simp only [Function.comp_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), hz]
    rw [h z hz, h _ hs]

/-- Partial fractions: `∑_k 1 / ∏_{j ≠ k} (x_k - x_j) = 0` for at least two distinct nodes. -/
theorem mo114015_pf (n : ℕ) (x : ℕ → ℚ) (hx : Set.InjOn x (Finset.range (n + 2) : Set ℕ)) :
    ∑ k ∈ Finset.range (n + 2), 1 / ∏ j ∈ (Finset.range (n + 2)).erase k, (x k - x j) = 0 := by
  have h := Lagrange.coeff_eq_sum (s := Finset.range (n + 2)) (v := x) hx
    (P := (1 : Polynomial ℚ)) (by
      rw [Polynomial.degree_one, Finset.card_range]; exact_mod_cast Nat.succ_pos _)
  rw [Finset.card_range] at h
  simp only [Polynomial.eval_one] at h
  rw [← h, Polynomial.coeff_one]
  simp

theorem mo114015_main : type_of% @OMA.S_mo_114015.main := by
  intro m
  induction m with
  | zero =>
    intro f x _
    simp [coxeterOp]
  | succ m ih =>
    intro f x hinj
    rw [show m + 1 + 1 = m + 2 from rfl] at hinj ⊢
    set c := x (m + 1) with hc
    set g : ℚ → ℚ := fun t => (f c - f t) / (t - c) with hg
    rw [mo114015_rec]
    have h1 : coxeterOp m (divDiff m (fun y => f (y (m + 1)))) x =
        coxeterOp m (fun y => g (y m)) x := by
      refine mo114015_freeze m _ _ (m + 1) c (by omega) (fun y hy => ?_) x rfl
      unfold divDiff
      simp only [Function.comp_apply, Equiv.swap_apply_right, hg, hy]
      try rw [← neg_sub (f c), ← neg_sub (y m), neg_div_neg_eq]
    rw [h1, ih g x (hinj.mono (by
      intro t ht; simp only [Finset.coe_range, Set.mem_Iio] at ht ⊢; omega))]
    -- algebra
    have hne : ∀ k ∈ Finset.range (m + 1), x k - c ≠ 0 := by
      intro k hk h0
      have := hinj (by simp only [Finset.coe_range, Set.mem_Iio]; simp at hk; omega)
        (by simp only [Finset.coe_range, Set.mem_Iio]; omega) (sub_eq_zero.mp h0)
      simp at hk; omega
    have hP : ∀ k ∈ Finset.range (m + 1),
        ∏ j ∈ (Finset.range (m + 2)).erase k, (x k - x j) =
          (∏ j ∈ (Finset.range (m + 1)).erase k, (x k - x j)) * (x k - c) := by
      intro k hk
      have hk' : k ≠ m + 1 := by simp at hk; omega
      rw [Finset.range_add_one (n := m + 1), Finset.erase_insert_of_ne (Ne.symm hk'),
        Finset.prod_insert (by simp), mul_comm]
    have hQ : (Finset.range (m + 2)).erase (m + 1) = Finset.range (m + 1) := by
      rw [Finset.range_add_one (n := m + 1), Finset.erase_insert (by simp)]
    have hpf := mo114015_pf m x hinj
    rw [Finset.sum_range_succ, hQ] at hpf
    conv_rhs => rw [Finset.sum_range_succ, hQ]
    rw [Finset.sum_congr rfl (fun k hk => by rw [hP k hk])] at hpf
    conv_rhs => rw [Finset.sum_congr rfl (fun k hk => by rw [hP k hk])]
    rw [← hc] at hpf
    set Q := ∏ j ∈ Finset.range (m + 1), (c - x j)
    have hB : ∑ k ∈ Finset.range (m + 1),
        1 / ((∏ j ∈ (Finset.range (m + 1)).erase k, (x k - x j)) * (x k - c)) = -(1 / Q) := by
      linarith
    have key : ∑ k ∈ Finset.range (m + 1),
        g (x k) / ∏ j ∈ (Finset.range (m + 1)).erase k, (x k - x j) =
        f c * ∑ k ∈ Finset.range (m + 1),
          1 / ((∏ j ∈ (Finset.range (m + 1)).erase k, (x k - x j)) * (x k - c)) -
        ∑ k ∈ Finset.range (m + 1),
          f (x k) / ((∏ j ∈ (Finset.range (m + 1)).erase k, (x k - x j)) * (x k - c)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [hg]
      rw [div_div, mul_comm (x k - c), mul_one_div, ← sub_div]
    rw [key, hB, pow_succ]
    ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_114015.main := OMA.Helpers.mo114015_main
