import OMAStatements.S_mo_200925
import Mathlib

/-! Each term equals `1 / n` because `(a i j)^2 = 1` and `(sqrt n)^2 = n`; there are `n^2` terms. -/

theorem OMA.solution : type_of% @OMA.S_mo_200925.main := by
  intro n a hn ha
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ i j, (a i j / Real.sqrt n) ^ 2 = 1 / (n : ℝ) := by
    intro i j
    rw [div_pow, ha i j, Real.sq_sqrt hn'.le]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
