import OMAStatements.S_mo_179309

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_179309.main := by
  refine ⟨fun n ε hε hε1 => ?_, fun n err ε herr => ?_⟩
  · have hn : (0 : ℝ) < n + 1 := by positivity
    refine ⟨fun i => if i = 0 then 1 - ε / 2 else ε / (2 * (n + 1)), fun i => ?_, ?_, ?_⟩
    · show 0 < (if i = 0 then 1 - ε / 2 else ε / (2 * ((n : ℝ) + 1)))
      split_ifs
      · linarith
      · positivity
    · rw [Fin.sum_univ_succ]
      simp only [Fin.succ_ne_zero, if_false, if_true, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      field_simp
      ring
    · rw [Fin.sum_univ_succ]
      simp only [Fin.succ_ne_zero, if_false, if_true, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      have : ((n : ℝ) + 1) * (ε / (2 * (n + 1))) = ε / 2 := by field_simp
      linarith
  · have hn : (0 : ℝ) < n + 1 := by positivity
    rw [div_le_iff₀ hn]
    calc (∑ i, err i) ≤ ∑ _i : Fin (n + 1), ε := sum_le_sum (fun i _ => herr i)
      _ = ε * (n + 1) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
