import OMAStatements.S_arxiv_1805_09126
import Mathlib

/-!
Proof of the statement for arXiv 1805.09126 (summation-by-parts product rules and a sign condition
for difference stencils).

1. Periodic product rule: with `u±`, `v±` the values at `i ± 1`, expanding
   `(u+ + u-) (v+ - v-) + (u+ - u-) (v+ + v-) = 2 (u+ v+ - u- v-)` gives the identity.
2. Bounded grid: the interior nodes use the same computation; at the node `0` the one-sided
   closure satisfies `(u1 + u0) (v1 - v0) + (u1 - u0) (v1 + v0) = 2 (u1 v1 - u0 v0)`, and the
   node `N` is symmetric.
3. Write `d k = x (j + k) - x j`. If every `c k` with `k ≠ 0` were nonnegative, the fourth moment
   `∑ c k d k ^ 4 = 0` would force `c k d k ^ 4 = 0` for every `k` (the term `k = 0` has `d 0 = 0`),
   so `c k d k ^ 2 = 0` for every `k`, and the second moment would be `0`, not `2`.
-/

namespace OMA.Helpers

open OMA.S_arxiv_1805_09126

theorem perRule1805 (n : ℕ) (h : ℝ) (u v : ZMod n → ℝ) (i : ZMod n) (hh : 0 < h) :
    perD n h (fun l => u l * v l) i = perA n u i * perD n h v i + perD n h u i * perA n v i := by
  unfold perD perA
  field_simp
  ring

theorem bdRule1805 (N : ℕ) (h : ℝ) (u v : ℕ → ℝ) (i : ℕ) (hh : 0 < h) (hN : 1 ≤ N) (hi : i ≤ N) :
    bdD N h (fun l => u l * v l) i = bdA N u i * bdD N h v i + bdD N h u i * bdA N v i := by
  unfold bdD bdA
  split_ifs <;> field_simp <;> ring

theorem signRule1805 (x : ℤ → ℝ) (j : ℤ) (s : Finset ℤ) (c : ℤ → ℝ)
    (hm : ∀ m : ℕ, m ≤ 4 → ∑ k ∈ s, c k * (x (j + k) - x j) ^ m = if m = 2 then 2 else 0) :
    ∃ k ∈ s, k ≠ 0 ∧ c k < 0 := by
  by_contra hcon
  push_neg at hcon
  have hnn : ∀ k ∈ s, 0 ≤ c k * (x (j + k) - x j) ^ 4 := by
    intro k hk
    by_cases h0 : k = 0
    · subst h0
      simp
    · exact mul_nonneg (hcon k hk h0) (by positivity)
  have h4 := hm 4 (by norm_num)
  simp only [show (4 : ℕ) ≠ 2 by norm_num, if_false] at h4
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h4
  have h2 := hm 2 (by norm_num)
  simp only [if_true] at h2
  have hz2 : ∑ k ∈ s, c k * (x (j + k) - x j) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk4 := hz k hk
    rcases mul_eq_zero.1 hk4 with hc | hd
    · rw [hc, zero_mul]
    · have : x (j + k) - x j = 0 := pow_eq_zero_iff (by norm_num) |>.1 hd
      rw [this]
      ring
  rw [hz2] at h2
  norm_num at h2

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_09126.main :=
  ⟨fun n h u v i hh => OMA.Helpers.perRule1805 n h u v i hh,
    fun N h u v i hh hN hi => OMA.Helpers.bdRule1805 N h u v i hh hN hi,
    fun x j s c hm => OMA.Helpers.signRule1805 x j s c hm⟩
