import OMAStatements.S_mo_389425

namespace OMA.Helpers

theorem mo389425_rank (n : ℕ) (f g : Fin n → ℕ → ℝ)
    (h : ∀ x y : ℕ, (if x = y then (1 : ℝ) else 0) = ∑ k, f k x * g k y) : False := by
  let A : Matrix (Fin (n + 1)) (Fin n) ℝ := Matrix.of fun i k => f k i
  let B : Matrix (Fin n) (Fin (n + 1)) ℝ := Matrix.of fun k j => g k j
  have hAB : A * B = 1 := by
    ext i j
    simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [← h i j]
    by_cases hij : i = j
    · simp [hij]
    · have : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
      simp [hij, this]
  have h1 : (A * B).rank ≤ n := (Matrix.rank_mul_le_left A B).trans
    ((Matrix.rank_le_width A).trans (by simp))
  rw [hAB, Matrix.rank_one] at h1
  simp at h1

end OMA.Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389425.main) := by
  intro h
  obtain ⟨n, f, g, hfg⟩ := h (fun p => if p.1 = p.2 then 1 else 0)
  exact OMA.Helpers.mo389425_rank n f g (fun x y => hfg x y)
