import OMAStatements.S_mo_83962
import Mathlib

/-!
Proof idea. At q = 1 the three branches of the recursion are Pascal's rule, Pascal's rule again
(the factor (1 + 1)/2 is 1) and C(2j+2, j+1) = 2 C(2j+1, j); induction on n.
-/

namespace OMA.Helpers
open OMA.S_mo_83962

theorem mo83962_P_one : ∀ n k : ℕ, 2 * k ≤ n → P n k 1 = (n.choose k : ℝ)
  | 0, k, h => by
    have hk : k = 0 := by omega
    subst hk; simp [P]
  | n + 1, k, h => by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simp [P]; norm_num
      · have h1 : 2 * 0 + 2 ≤ n + 1 := by omega
        simp only [P, h1, if_true]
        rw [mo83962_P_one n 0 (by omega)]; simp
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have ihp : P n j 1 = (n.choose j : ℝ) := mo83962_P_one n j (by omega)
      have hne : (j + 1 = 0) = False := by simp
      by_cases c1 : 2 * (j + 1) + 2 ≤ n + 1
      · simp only [P, c1, if_true, hne, if_false, Nat.add_sub_cancel]
        rw [ihp, mo83962_P_one n (j + 1) (by omega), Nat.choose_succ_succ']
        push_cast; ring
      · by_cases c2 : 2 * (j + 1) + 1 = n + 1
        · simp only [P, c1, c2, if_true, if_false, hne, Nat.add_sub_cancel]
          rw [ihp, mo83962_P_one n (j + 1) (by omega), Nat.choose_succ_succ']
          push_cast; ring
        · have c3 : 2 * (j + 1) = n + 1 := by omega
          simp only [P, hne, if_false, Nat.add_sub_cancel]
          rw [if_neg c1, if_neg c2, if_pos c3, ihp]
          have hn : n = 2 * j + 1 := by omega
          subst hn
          have key : (2 * j + 1 + 1).choose (j + 1) = 2 * (2 * j + 1).choose j := by
            rw [Nat.choose_succ_succ']
            have := Nat.choose_symm_of_eq_add (n := 2 * j + 1) (a := j) (b := j + 1) (by omega)
            omega
          rw [key]; push_cast; ring

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_83962.main := OMA.Helpers.mo83962_P_one
