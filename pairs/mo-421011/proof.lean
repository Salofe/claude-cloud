import OMAStatements.S_mo_421011

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_421011.main) := by
  intro h
  let ψ : ℝ → ℝ := fun k => Real.exp (-k ^ 2)
  let f : ℝ → ℝ := fun x => Real.sqrt Real.pi * Real.exp (-x ^ 2 / 4)
  have hint : MeasureTheory.Integrable ψ := by
    have := integrable_exp_neg_mul_sq (b := 1) one_pos
    simpa [ψ] using this
  have hfour : ∀ x, (f x : ℂ) = ∫ k : ℝ,
      (ψ k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
    intro x
    have e : ∀ k : ℝ, (ψ k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
        Complex.exp ((-1 : ℂ) * (k : ℂ) ^ 2 + (Complex.I * x) * k + 0) := by
      intro k
      simp only [ψ, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp_rw [e]
    rw [integral_cexp_quadratic (by norm_num) (Complex.I * x) 0]
    simp only [f]
    push_cast
    have hs : ((Real.sqrt Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
      push_cast
      rfl
    rw [hs]
    congr 1
    · congr 1
      ring
    · congr 1
      ring_nf
      rw [Complex.I_sq]
      ring
  obtain ⟨x0, hx0⟩ := h ψ f (fun k => Real.exp_pos _) hint hfour
  have := hx0 (|x0| + 1)
  simp only [f] at this
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have h2 : Real.exp (-(|x0| + 1) ^ 2 / 4) < Real.exp (-x0 ^ 2 / 4) := by
    apply Real.exp_lt_exp.mpr
    have : x0 ^ 2 = |x0| ^ 2 := (sq_abs x0).symm
    nlinarith [abs_nonneg x0]
  nlinarith [mul_lt_mul_of_pos_left h2 hpi]
