import OMAStatements.S_mo_379144

namespace OMA.Helpers
open OMA.S_mo_379144

theorem euler379144_sign (n : ℤ) : sign (-n * n) = sign n := by
  unfold sign
  have : Even (-n * n) ↔ Even n := by
    rw [neg_mul, even_neg, Int.even_mul, or_self]
  by_cases h : Even n
  · rw [if_pos h, if_pos (this.mpr h)]
  · rw [if_neg h, if_neg (fun h' => h (this.mp h'))]

end OMA.Helpers

open OMA.S_mo_379144 OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_379144.main := by
  intro K _ S b w x I deg
  simp only [cap, braid, weighted, cup, if_true, deg, I]
  rw [Fintype.sum_sigma]
  simp only [euler379144_sign, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [Finset.sum_mul]
  rw [← Finset.sum_coe_sort S]
  apply Finset.sum_congr rfl
  intro n _
  ring
