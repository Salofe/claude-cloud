import OMAStatements.S_mo_378802

namespace OMA.Helpers

open Finset

theorem mo378802_gen (a : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * a k
      = ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * ((n + 1).choose (k + 1) : ℂ) *
          ∑ j ∈ range (k + 1), a j := by
  set P : ℕ → ℂ := fun k => ∑ j ∈ range k, a j with hP
  have hS : ∀ k, ∑ j ∈ range (k + 1), a j = P (k + 1) := fun k => rfl
  have ha : ∀ k, a k = P (k + 1) - P k := by
    intro k
    simp only [hP, sum_range_succ]
    ring
  simp only [hS]
  have e1 : ∀ k ∈ range (n + 1), (-1 : ℂ) ^ k * ((n + 1).choose (k + 1) : ℂ) * P (k + 1) =
      (-1 : ℂ) ^ k * (n.choose k : ℂ) * P (k + 1) +
        (-1 : ℂ) ^ k * (n.choose (k + 1) : ℂ) * P (k + 1) := by
    intro k _
    rw [Nat.choose_succ_succ]
    push_cast
    ring
  rw [sum_congr rfl e1, sum_add_distrib]
  have e2 : ∀ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * a k =
      (-1 : ℂ) ^ k * (n.choose k : ℂ) * P (k + 1) - (-1 : ℂ) ^ k * (n.choose k : ℂ) * P k := by
    intro k _
    rw [ha k]
    ring
  rw [sum_congr rfl e2, sum_sub_distrib]
  have e3 : ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) * P k =
      -∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose (k + 1) : ℂ) * P (k + 1) := by
    rw [sum_range_succ', sum_range_succ (fun k => (-1 : ℂ) ^ k * (n.choose (k + 1) : ℂ) * P (k + 1))]
    simp only [hP, range_zero, sum_empty, mul_zero, add_zero, Nat.choose_succ_self, Nat.cast_zero,
      zero_mul]
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro k _
    ring
  rw [e3]
  ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_378802.main := by
  intro θ z n
  exact OMA.Helpers.mo378802_gen (fun k => θ (k + 1) / ((k : ℂ) + 1) ^ z) n
