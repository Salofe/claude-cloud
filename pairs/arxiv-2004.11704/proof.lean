import OMAStatements.S_arxiv_2004_11704
import Mathlib

/-!
Proof idea: direct computation. With `w = γ l`, `s = sin (w t)`, `F = exp (E t / (8 γ^2))` and
`E' = ε s^2`, one has `v' = cos (w t) F + (s / w) F (ε s^2 / (8 γ^2))`, and differentiating
again gives `-(l^2 c v)` after `sin (2 w t) = 2 s cos (w t)`; the identity is checked by
`field_simp` and `ring`.
-/

open Real

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_11704.main := by
  intro γ l ε ε' E hγ hl hε hE
  have hw : γ * l ≠ 0 := mul_ne_zero hγ hl
  have h8 : (8 : ℝ) * γ ^ 2 ≠ 0 := by positivity
  have hsin : ∀ t, HasDerivAt (fun t => sin (γ * l * t)) (cos (γ * l * t) * (γ * l)) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul (γ * l)).sin
    simpa using this
  have hcos : ∀ t, HasDerivAt (fun t => cos (γ * l * t)) (-sin (γ * l * t) * (γ * l)) t := by
    intro t
    have := ((hasDerivAt_id t).const_mul (γ * l)).cos
    simpa using this
  have hF : ∀ t, HasDerivAt (fun t => exp (E t / (8 * γ ^ 2)))
      (exp (E t / (8 * γ ^ 2)) * (ε t * sin (γ * l * t) ^ 2 / (8 * γ ^ 2))) t :=
    fun t => ((hE t).div_const _).exp
  have hG : ∀ t, HasDerivAt (fun t => ε t * sin (γ * l * t) ^ 2 / (8 * γ ^ 2))
      ((ε' t * sin (γ * l * t) ^ 2 + ε t * (2 * sin (γ * l * t) * (cos (γ * l * t) * (γ * l))))
        / (8 * γ ^ 2)) t := by
    intro t
    have h2 := (hsin t).pow 2
    refine (((hε t).mul h2).div_const (8 * γ ^ 2)).congr_deriv ?_
    simp only [Pi.pow_apply]
    push_cast
    ring
  refine ⟨fun t => cos (γ * l * t) * exp (E t / (8 * γ ^ 2)) +
    sin (γ * l * t) / (γ * l) * exp (E t / (8 * γ ^ 2)) *
      (ε t * sin (γ * l * t) ^ 2 / (8 * γ ^ 2)), ?_, ?_⟩
  · intro t
    refine (((hsin t).div_const (γ * l)).mul (hF t)).congr_deriv ?_
    field_simp
  · intro t
    have hA := (hcos t).mul (hF t)
    have hB := (((hsin t).div_const (γ * l)).mul (hF t)).mul (hG t)
    have h2 : sin (2 * γ * l * t) = 2 * sin (γ * l * t) * cos (γ * l * t) := by
      rw [show 2 * γ * l * t = 2 * (γ * l * t) by ring, sin_two_mul]
    refine (hA.add hB).congr_deriv ?_
    simp only [OMA.S_arxiv_2004_11704.c, OMA.S_arxiv_2004_11704.v, Pi.mul_apply]
    rw [h2]
    field_simp
    ring
