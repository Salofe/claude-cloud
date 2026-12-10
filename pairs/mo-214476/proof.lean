import OMAStatements.S_mo_214476

theorem OMA.solution : type_of% @OMA.S_mo_214476.main := by
  intro n i j χ V _ _ D K L H E C B R hK hH hE hL hR
  have hsum : ∑ k, R k k = (n : ℂ) * (if i = j then 1 else 0) + (if i = j then 1 else 0) -
      ∑ k, ∑ m, C k m * B k m := by
    simp only [hR, if_true, mul_one]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    congr 1
    · simp
    · by_cases hij : i = j
      · subst hij
        simp
      · simp only [hij, if_false]
        rw [Finset.sum_eq_zero]
        intro k _
        by_cases h1 : i = k
        · subst h1
          simp [hij]
        · simp [h1]
  rw [map_smul, hE, map_add, map_sub, map_smul, hK, hH, hL, hsum, smul_eq_mul, smul_eq_mul]
  split_ifs <;> ring
