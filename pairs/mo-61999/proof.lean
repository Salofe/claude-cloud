import OMAStatements.S_mo_61999

namespace OMA.Helpers

open OMA.S_mo_61999

theorem mo61999_formula (n : ℕ) (T : E n →ₗ[ℝ] E n) (f : E n → E n) (x : E n) (k : ℕ) :
    (fun y => T y + f y)^[k] x = (T ^ k) x + ∑ i ∈ Finset.range k,
      (T ^ (k-1-i)) (f ((fun y => T y + f y)^[i] x)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    show T ((fun y => T y + f y)^[k] x) + f ((fun y => T y + f y)^[k] x) = _
    nth_rewrite 1 [ih]
    rw [map_add, Finset.sum_range_succ, map_sum, pow_succ', Module.End.mul_apply]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Module.End.one_apply]
    have hs : ∀ i ∈ Finset.range k, T ((T ^ (k - 1 - i)) (f ((fun y => T y + f y)^[i] x))) =
        (T ^ (k - i)) (f ((fun y => T y + f y)^[i] x)) := by
      intro i hi
      have hik : k - i = (k - 1 - i) + 1 := by
        have := Finset.mem_range.mp hi; omega
      rw [hik, pow_succ', Module.End.mul_apply]
    rw [Finset.sum_congr rfl hs]
    rw [add_assoc]

theorem mo61999_bound (n : ℕ) (T : E n →ₗ[ℝ] E n) (f : E n → E n) (x : E n) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hT : ∀ y, ‖T y‖ ≤ a * ‖y‖) (hf : ∀ y, ‖f y‖ ≤ b * ‖y‖) (k : ℕ) :
    ‖(fun y => T y + f y)^[k] x‖ ≤ (a + b) ^ k * ‖x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set z := (fun y => T y + f y)^[k] x
    have hab : 0 ≤ a + b := by linarith
    calc ‖T z + f z‖ ≤ ‖T z‖ + ‖f z‖ := norm_add_le _ _
      _ ≤ a * ‖z‖ + b * ‖z‖ := add_le_add (hT z) (hf z)
      _ = (a + b) * ‖z‖ := by ring
      _ ≤ (a + b) * ((a + b) ^ k * ‖x‖) := mul_le_mul_of_nonneg_left ih hab
      _ = (a + b) ^ (k + 1) * ‖x‖ := by ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_61999.main := by
  intro n T f x S
  refine ⟨fun k => OMA.Helpers.mo61999_formula n T f x k, ?_⟩
  intro a b ha hb hab hT hf
  have hlim : Filter.Tendsto (fun k : ℕ => (a + b) ^ k * ‖x‖) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) hab).mul_const ‖x‖
    simpa using this
  exact squeeze_zero_norm (fun k => OMA.Helpers.mo61999_bound n T f x a b ha hb hT hf k) hlim
