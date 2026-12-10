import OMAStatements.S_mo_53534

open OMA.S_mo_53534 in
theorem OMA.solution : type_of% @OMA.S_mo_53534.main := by
  intro h
  let s : W := Equiv.swap 0 1
  have hs1 : s ≠ 1 := by decide
  have hKL : KL s 1 := by
    intro S I hT hy
    have hC1 : OMA.S_mo_53534.C 1 = ((1 : R), (0 : R)) := by simp [OMA.S_mo_53534.C]
    rw [hC1] at hy
    have h01 : ((0 : R), (1 : R)) ∈ I := by
      have := hT _ hy
      simpa [Tmul] using this
    have hCs : OMA.S_mo_53534.C s =
        (AddMonoidAlgebra.single (1 : ℤ) (1 : ℤ) : R) • ((1 : R), (0 : R)) + ((0 : R), (1 : R)) := by
      simp only [OMA.S_mo_53534.C, if_neg hs1]
      ext <;> simp
    rw [hCs]
    exact I.add_mem (I.smul_mem _ hy) h01
  have hSt : ¬ Stein s 1 := by
    intro hS
    let A : M := fun i j => if i = 0 ∧ j = 1 then 1 else 0
    have hA1 : sat 1 A := by
      refine ⟨1, 1, A, fun i j _ => ?_, by simp, by simp, ?_, ?_, by simp⟩
      · fin_cases i <;> fin_cases j <;> simp_all
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [A]
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [A]
    obtain ⟨g, h', N, _, _, _, hN1, hN2, hAN⟩ := hS A hA1
    have hN0 : N = 0 := by
      ext i j
      fin_cases i <;> fin_cases j
      · exact hN1 0 0 le_rfl
      · have := hN2 1 0 (by decide)
        simpa [s] using this
      · exact hN1 1 0 (by decide)
      · exact hN1 1 1 le_rfl
    have := congrFun (congrFun hAN 0) 1
    rw [hN0] at this
    simp [A] at this
  exact hSt ((h s 1).mp hKL)
