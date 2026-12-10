import OMAStatements.S_mo_458327
import Mathlib

namespace OMA.Helpers

open OMA.S_mo_458327

theorem m458_step (p : IntPoly) (n : Nat) (top sub : Int) (a : Nat) (ha : 1 ≤ a) (hn : 1 ≤ n)
    (hz : ∀ k, n < k → p k = 0) (ht : p n = top) (hs : p (n - 1) = sub) :
    (∀ k, n + a < k → polyMulOneMinus p a k = 0) ∧ polyMulOneMinus p a (n + a) = -top ∧
      polyMulOneMinus p a (n + a - 1) = (if a = 1 then top else 0) - sub := by
  refine ⟨fun k hk => ?_, ?_, ?_⟩
  · unfold polyMulOneMinus
    rw [if_neg (by omega), hz k (by omega), hz (k - a) (by omega)]
    simp
  · unfold polyMulOneMinus
    rw [if_neg (by omega), hz (n + a) (by omega), show n + a - a = n by omega, ht]
    simp
  · unfold polyMulOneMinus
    rw [if_neg (by omega), show n + a - 1 - a = n - 1 by omega, hs]
    by_cases h1 : a = 1
    · subst h1; rw [if_pos rfl, show n + 1 - 1 = n by omega, ht]
    · rw [if_neg h1, hz (n + a - 1) (by omega)]

theorem m458_base (a : Nat) (ha : 1 ≤ a) :
    (∀ k, a < k → polyMulOneMinus polyOne a k = 0) ∧ polyMulOneMinus polyOne a a = -1 ∧
      polyMulOneMinus polyOne a (a - 1) = if a = 1 then 1 else 0 := by
  refine ⟨fun k hk => ?_, ?_, ?_⟩
  · unfold polyMulOneMinus polyOne
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp
  · unfold polyMulOneMinus polyOne
    rw [if_neg (by omega), if_neg (by omega), Nat.sub_self, if_pos rfl]
    simp
  · unfold polyMulOneMinus polyOne
    rw [if_pos (by omega)]
    by_cases h1 : a = 1
    · subst h1; simp
    · rw [if_neg (by omega), if_neg h1]

theorem m458_denom (a : Fin 5 → Nat) (ha : ∀ i, a i ≥ 1) :
    (∀ k, weightSum a < k → weightDenom a k = 0) ∧ weightDenom a (weightSum a) = -1 ∧
      weightDenom a (weightSum a - 1) = (countWeightOne a : Int) := by
  have h0 := ha 0; have h1 := ha 1; have h2 := ha 2; have h3 := ha 3; have h4 := ha 4
  obtain ⟨z1, t1, s1⟩ := m458_base (a 0) h0
  obtain ⟨z2, t2, s2⟩ := m458_step _ _ _ _ (a 1) h1 h0 z1 t1 s1
  obtain ⟨z3, t3, s3⟩ := m458_step _ _ _ _ (a 2) h2 (by omega) z2 t2 s2
  obtain ⟨z4, t4, s4⟩ := m458_step _ _ _ _ (a 3) h3 (by omega) z3 t3 s3
  obtain ⟨z5, t5, s5⟩ := m458_step _ _ _ _ (a 4) h4 (by omega) z4 t4 s4
  have hs : weightSum a = a 0 + a 1 + a 2 + a 3 + a 4 := rfl
  refine ⟨fun k hk => z5 k (by rw [hs] at hk; exact hk), ?_, ?_⟩
  · rw [hs]; unfold weightDenom; rw [t5]; simp
  · rw [hs]; unfold weightDenom; rw [s5]
    unfold countWeightOne
    split_ifs <;> simp_all

end OMA.Helpers

open OMA.S_mo_458327 OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_458327.main := by
  refine ⟨fun h01 h02 h0 => ?_, ⟨by decide, fun d hd => ?_⟩, fun a ha => ?_, ?_⟩
  · subst h0; unfold surfaceChi; constructor <;> omega
  · unfold p4HypersurfaceChi choose4
    have hm : (5 : Int) ≤ ((d - 1 : Nat) : Int) := by omega
    set m : Int := ((d - 1 : Nat) : Int)
    have hprod : (120 : Int) ≤ m * (m - 1) * (m - 2) * (m - 3) := by
      have h1 : (5 : Int) * 4 ≤ m * (m - 1) := by nlinarith
      have h2 : (3 : Int) * 2 ≤ (m - 2) * (m - 3) := by nlinarith
      nlinarith
    have : (5 : Int) ≤ m * (m - 1) * (m - 2) * (m - 3) / 24 := by
      rw [Int.le_ediv_iff_mul_le (by norm_num)]; linarith
    linarith
  · obtain ⟨hz, ht, hsb⟩ := m458_denom a ha
    have hs5 : 5 ≤ weightSum a := by
      have := ha 0; have := ha 1; have := ha 2; have := ha 3; have := ha 4
      unfold weightSum; omega
    refine ⟨?_, fun k hk => ?_, ?_⟩
    · unfold weightDenom polyMulOneMinus polyOne
      have := ha 0; have := ha 1; have := ha 2; have := ha 3; have := ha 4
      simp [show 0 < a 0 by omega, show 0 < a 1 by omega, show 0 < a 2 by omega,
        show 0 < a 3 by omega, show 0 < a 4 by omega]
    · unfold remainderNum oneMinusXPow polyMulXPlusC
      rcases Nat.lt_or_ge (weightSum a + 1) k with h | h
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hz (k - 1) (by omega),
          hz k (by omega)]
        simp
      · rcases Nat.eq_or_lt_of_le h with h' | h'
        · subst h'
          rw [if_neg (by omega), if_pos rfl, if_neg (by omega), show weightSum a + 1 - 1 =
            weightSum a by omega, ht, hz (weightSum a + 1) (by omega)]
          simp
        · have hk : k = weightSum a := by omega
          subst hk
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hsb, ht]
          ring
    · unfold remainderNum oneMinusXPow polyMulXPlusC
      have := ha 0
      rw [if_pos rfl, if_neg (by omega), if_pos rfl]
      have h0 : weightDenom a 0 = 1 := by
        unfold weightDenom polyMulOneMinus polyOne
        have := ha 0; have := ha 1; have := ha 2; have := ha 3; have := ha 4
        simp [show 0 < a 0 by omega, show 0 < a 1 by omega, show 0 < a 2 by omega,
          show 0 < a 3 by omega, show 0 < a 4 by omega]
      rw [h0]; ring
  · refine ⟨by unfold IsWellFormedWeights; decide, by decide, by decide, fun x hx i => ?_,
      ⟨by norm_num, fun k h1 h2 => by interval_cases k; decide⟩,
      ⟨by norm_num, fun k h1 h2 => by interval_cases k <;> decide⟩, by decide, by decide⟩
    obtain ⟨h0, h1, h2, h3, h4⟩ := hx
    fin_cases i
    · exact pow_eq_zero_iff (by norm_num) |>.mp (by linarith : x 0 ^ 11 = 0)
    · exact pow_eq_zero_iff (by norm_num) |>.mp (by linarith : x 1 ^ 5 = 0)
    · exact pow_eq_zero_iff (by norm_num) |>.mp (by linarith : x 2 ^ 5 = 0)
    · exact pow_eq_zero_iff (by norm_num) |>.mp (by linarith : x 3 ^ 3 = 0)
    · exact pow_eq_zero_iff (by norm_num) |>.mp (by linarith : x 4 ^ 3 = 0)
