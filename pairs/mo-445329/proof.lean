import OMAStatements.S_mo_445329

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445329.main) := by
  intro h
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
  have hR1 : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      (1 / 2 : ℂ) • (OMA.S_mo_445329.S (OMA.S_mo_445329.S X) + ((1 : ℝ) : ℂ) • X) = X := by
    intro X
    simp only [OMA.S_mo_445329.S, Matrix.conjTranspose_conjTranspose, Complex.ofReal_one, one_smul]
    rw [← two_smul ℂ X, smul_smul]
    norm_num
  have hR2 : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      OMA.S_mo_445329.S (OMA.S_mo_445329.S ((1 / 2 : ℂ) • X)) + ((1 : ℝ) : ℂ) • ((1 / 2 : ℂ) • X) = X := by
    intro X
    simp only [OMA.S_mo_445329.S, Matrix.conjTranspose_conjTranspose, Complex.ofReal_one, one_smul]
    rw [← two_smul ℂ ((1 / 2 : ℂ) • X), smul_smul]
    norm_num
  have := h 2 (by norm_num) A 1 (by norm_num) (fun X => (1 / 2 : ℂ) • X) hR1 hR2 B 1
  have e := congrFun (congrFun this 0) 0
  simp [OMA.S_mo_445329.left, A, B, Matrix.mul_apply, Fin.sum_univ_two] at e
