import OMAStatements.S_mo_73538
import Mathlib

/-!
Proof idea. Along a line s -> x + s v the polynomial has derivative sum_i v_i (d_i f)(x + s v)
(induction on f), so its second derivative is the Hessian form. Convexity restricts to lines, where
a convex differentiable function has monotone derivative, hence nonnegative second derivative;
conversely a nonnegative second derivative on every line gives convexity on each segment.
-/

namespace OMA.Helpers
open MvPolynomial

theorem mo73538_line (f : MvPolynomial (Fin 3) ℝ) (x v : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => MvPolynomial.eval (x + s • v) f)
      (∑ i, v i * MvPolynomial.eval (x + t • v) (pderiv i f)) t := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]
    exact hasDerivAt_const t a
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p j hp =>
    have hl : HasDerivAt (fun s : ℝ => x j + s * v j) (v j) t := by
      simpa using ((hasDerivAt_id t).mul_const (v j)).const_add (x j)
    have this : HasDerivAt (fun s => MvPolynomial.eval (x + s • v) p * (x j + s * v j))
        ((∑ i, v i * MvPolynomial.eval (x + t • v) (pderiv i p)) * (x j + t * v j) +
          MvPolynomial.eval (x + t • v) p * v j) t := hp.mul hl
    have key : (fun s : ℝ => MvPolynomial.eval (x + s • v) (p * X j)) =
        fun s => MvPolynomial.eval (x + s • v) p * (x j + s * v j) := by
      funext s; simp
    rw [key]
    refine this.congr_deriv ?_
    simp only [pderiv_mul, pderiv_X, map_add, map_mul, eval_X, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Fin.sum_univ_three]
    fin_cases j <;> simp [Pi.single_apply] <;> ring

theorem mo73538_deriv (f : MvPolynomial (Fin 3) ℝ) (x v : Fin 3 → ℝ) :
    deriv (fun s : ℝ => MvPolynomial.eval (x + s • v) f) =
      fun t => ∑ i, v i * MvPolynomial.eval (x + t • v) (pderiv i f) := by
  funext t; exact (mo73538_line f x v t).deriv

theorem mo73538_deriv2 (f : MvPolynomial (Fin 3) ℝ) (x v : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (deriv (fun s : ℝ => MvPolynomial.eval (x + s • v) f))
      (∑ i, v i * ∑ j, v j * MvPolynomial.eval (x + t • v) (pderiv j (pderiv i f))) t := by
  rw [mo73538_deriv]
  exact HasDerivAt.fun_sum (fun i _ => (mo73538_line (pderiv i f) x v t).const_mul (v i))

theorem mo73538_main : type_of% @OMA.S_mo_73538.main := by
  intro f
  set F : (Fin 3 → ℝ) → ℝ := fun y => MvPolynomial.eval y f
  have hQ : ∀ y w : Fin 3 → ℝ, (∑ i, w i * ∑ j, w j * MvPolynomial.eval y (pderiv j (pderiv i f))) =
      ∑ i, ∑ j, w i * w j * MvPolynomial.eval y (pderiv i (pderiv j f)) := by
    intro y w
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    ring
  have hdiff : ∀ y w : Fin 3 → ℝ, Differentiable ℝ (fun s : ℝ => MvPolynomial.eval (y + s • w) f) :=
    fun y w t => (mo73538_line f y w t).differentiableAt
  have hdiff2 : ∀ y w : Fin 3 → ℝ,
      Differentiable ℝ (deriv (fun s : ℝ => MvPolynomial.eval (y + s • w) f)) :=
    fun y w t => (mo73538_deriv2 f y w t).differentiableAt
  constructor
  · intro hc x v
    have hg : ConvexOn ℝ Set.univ (fun s : ℝ => MvPolynomial.eval (x + s • v) f) := by
      refine ⟨convex_univ, fun s1 _ s2 _ a b ha hb hab => ?_⟩
      have e : x + (a • s1 + b • s2) • v = a • (x + s1 • v) + b • (x + s2 • v) := by
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [show a = 1 - b by linarith]
        ring
      simp only
      rw [e]
      exact hc.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    have hmono : Monotone (deriv (fun s : ℝ => MvPolynomial.eval (x + s • v) f)) :=
      monotoneOn_univ.mp (hg.monotoneOn_deriv (fun t _ => hdiff x v t))
    have h0 := hmono.deriv_nonneg (x := 0)
    rw [(mo73538_deriv2 f x v 0).deriv, zero_smul, add_zero, hQ] at h0
    exact h0
  · intro hH
    refine ⟨convex_univ, fun y _ z _ a b ha hb hab => ?_⟩
    have hg : ConvexOn ℝ Set.univ (fun s : ℝ => MvPolynomial.eval (y + s • (z - y)) f) := by
      apply convexOn_univ_of_deriv2_nonneg (hdiff y (z - y)) (hdiff2 y (z - y))
      intro t
      rw [Function.iterate_succ_apply, Function.iterate_one, (mo73538_deriv2 f y (z - y) t).deriv,
        hQ]
      exact hH _ _
    have := hg.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) ha hb hab
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_smul, add_zero, one_smul,
      add_sub_cancel] at this
    have e : y + b • (z - y) = a • y + b • z := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [show a = 1 - b by linarith]
      ring
    rw [e] at this
    exact this

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_73538.main := OMA.Helpers.mo73538_main
