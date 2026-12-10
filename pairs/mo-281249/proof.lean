import OMAStatements.S_mo_281249

namespace OMA.Helpers

open scoped NNReal

theorem mo281249_trunc_trace (N : ℕ) :
    OMA.S_mo_281249.trace (fun n => if n < N then (2 : ℝ≥0) ^ (n + 1) else 0) = N := by
  unfold OMA.S_mo_281249.trace
  have hterm : ∀ n : ℕ, (2 : ℝ≥0)⁻¹ ^ (n + 1) * (if n < N then (2 : ℝ≥0) ^ (n + 1) else 0)
      = if n < N then 1 else 0 := by
    intro n
    split_ifs
    · rw [← mul_pow, inv_mul_cancel₀ (two_ne_zero), one_pow]
    · rw [mul_zero]
  simp only [hterm]
  rw [tsum_eq_sum (s := Finset.range N)]
  · rw [Finset.sum_ite_of_true (fun n hn => Finset.mem_range.mp hn)]
    simp
  · intro n hn
    rw [if_neg (by simpa using hn)]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_281249.main := by
  rintro ⟨E, hadd, _, htr⟩
  let a : ℕ → NNReal := fun n => (2 : NNReal) ^ (n + 1)
  have key : ∀ N : ℕ, (N : NNReal) ≤ E a 0 := by
    intro N
    let b : ℕ → NNReal := fun n => if n < N then (2 : NNReal) ^ (n + 1) else 0
    let c : ℕ → NNReal := fun n => if n < N then 0 else (2 : NNReal) ^ (n + 1)
    have hsplit : a = b + c := by
      funext n
      simp only [a, b, c, Pi.add_apply]
      split_ifs <;> simp
    have hbd : ∃ C : NNReal, ∀ n, b n ≤ C := by
      refine ⟨(2 : NNReal) ^ (N + 1), fun n => ?_⟩
      simp only [b]
      split_ifs with h
      · exact pow_le_pow_right₀ (by norm_num) (by omega)
      · exact zero_le
    have hEb := htr b hbd
    have h1 : E a 0 = E b 0 + E c 0 := by
      rw [hsplit, hadd]
      rfl
    rw [h1, hEb, OMA.Helpers.mo281249_trunc_trace N]
    exact le_self_add
  have := key (⌈E a 0⌉₊ + 1)
  have h2 := Nat.le_ceil (E a 0)
  push_cast at this
  have h3 : (⌈E a 0⌉₊ : NNReal) + 1 ≤ ⌈E a 0⌉₊ := le_trans this h2
  simp at h3
