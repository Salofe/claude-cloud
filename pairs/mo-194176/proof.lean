import OMAStatements.S_mo_194176

open Matrix ComplexOrder in
theorem OMA.solution : type_of% @OMA.S_mo_194176.main := by
  intro n g
  set G : Matrix (Fin n) (Fin n) ℂ := (g : Matrix (Fin n) (Fin n) ℂ) with hG
  have hPS : (Gᴴ * G).PosSemidef := posSemidef_conjTranspose_mul_self G
  set hH := hPS.1
  set W : Matrix (Fin n) (Fin n) ℂ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  set lam := hH.eigenvalues
  have hW : W ∈ unitaryGroup (Fin n) ℂ := hH.eigenvectorUnitary.2
  have hWW : star W * W = 1 := (mem_unitaryGroup_iff').mp hW
  have hdiag : star W * (Gᴴ * G) * W = diagonal (fun i => (lam i : ℂ)) := by
    have := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    simpa [Function.comp_def] using this
  set h := G * W
  have hhh : hᴴ * h = diagonal (fun i => (lam i : ℂ)) := by
    rw [← hdiag]
    simp only [h, conjTranspose_mul, star_eq_conjTranspose]
    simp only [Matrix.mul_assoc]
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => hPS.eigenvalues_nonneg i
  have hdetG : G.det ≠ 0 := by
    have := g.isUnit.map (detMonoidHom : Matrix (Fin n) (Fin n) ℂ →* ℂ)
    exact this.ne_zero
  have hdetW : W.det ≠ 0 := by
    intro h0
    have := congrArg det hWW
    rw [det_mul, h0, mul_zero, det_one] at this
    exact zero_ne_one this
  have hlampos : ∀ i, 0 < lam i := by
    intro i
    rcases (hlam0 i).lt_or_eq with hp | hz
    · exact hp
    · exfalso
      have hd := congrArg det hhh
      rw [det_diagonal, det_mul, det_conjTranspose] at hd
      have hprod : ∏ j, ((lam j : ℝ) : ℂ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [← hz]; simp)
      rw [hprod] at hd
      have hdh : h.det ≠ 0 := by
        simp only [h, det_mul]
        exact mul_ne_zero hdetG hdetW
      have : star h.det * h.det ≠ 0 := mul_ne_zero (star_ne_zero.mpr hdh) hdh
      exact this hd
  set σ : Fin n → ℂ := fun i => ((Real.sqrt (lam i) : ℝ) : ℂ)
  have hσ0 : ∀ i, σ i ≠ 0 := by
    intro i
    simp only [σ, ne_eq, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.mpr (hlampos i)).ne'
  set U := h * diagonal (fun i => (σ i)⁻¹)
  have hUU : star U * U = 1 := by
    simp only [U, star_eq_conjTranspose, conjTranspose_mul, diagonal_conjTranspose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc hᴴ, hhh, diagonal_mul_diagonal, diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1
    funext i
    simp only [Pi.star_apply, σ]
    have hs : (Real.sqrt (lam i)) ^ 2 = lam i := Real.sq_sqrt (hlam0 i)
    have hsne : ((Real.sqrt (lam i) : ℝ) : ℂ) ≠ 0 := hσ0 i
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
    field_simp
    rw [← Complex.ofReal_pow, hs]
  have hU : U ∈ unitaryGroup (Fin n) ℂ := (mem_unitaryGroup_iff').mpr hUU
  refine ⟨star U, Unitary.star_mem hU, W, hW, σ, ?_⟩
  have hUσ : U * diagonal σ = h := by
    simp only [U]
    rw [Matrix.mul_assoc, diagonal_mul_diagonal]
    have : (fun i => (σ i)⁻¹ * σ i) = fun _ => (1 : ℂ) := by
      funext i; exact inv_mul_cancel₀ (hσ0 i)
    rw [this, diagonal_one, Matrix.mul_one]
  calc star U * G * W = star U * h := by simp only [h, Matrix.mul_assoc]
    _ = star U * (U * diagonal σ) := by rw [hUσ]
    _ = diagonal σ := by rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
