import OMAStatements.S_mo_73538

namespace OMA.Helpers
open OMA.S_mo_73538

theorem cvx73538_eval (p : MvPolynomial (Fin 3) ℝ) (x v : Fin 3 → ℝ) (t : ℝ) :
    (linePolynomial p x v).eval t = MvPolynomial.eval (x + t • v) p := by
  unfold linePolynomial
  rw [← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
  have h1 : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by
    ext; simp
  rw [h1]
  show _ = MvPolynomial.eval₂ (RingHom.id ℝ) (x + t • v) p
  congr 1
  funext i
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end OMA.Helpers

open OMA.S_mo_73538 OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_73538.main := by
  intro p hp a x hx y hy s t hs ht hst
  set q := linePolynomial p x (y - x)
  have hcv : ConvexOn ℝ Set.univ (fun r => q.eval r) := by
    apply convexOn_univ_of_deriv2_nonneg
    · exact Polynomial.differentiable q
    · have : deriv (fun r => q.eval r) = fun r => q.derivative.eval r := by
        funext r; exact Polynomial.deriv q
      rw [this]
      exact Polynomial.differentiable _
    · intro r
      have h1 : deriv (fun r => q.eval r) = fun r => q.derivative.eval r := by
        funext r; exact Polynomial.deriv q
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, Function.id_def]
      rw [h1]
      have h2 : deriv (fun r => q.derivative.eval r) = fun r => q.derivative.derivative.eval r := by
        funext r; exact Polynomial.deriv _
      rw [h2]
      exact hp x (y - x) r
  have hkey := hcv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) hs ht hst
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hkey
  have e0 : q.eval 0 = MvPolynomial.eval x p := by
    rw [cvx73538_eval]; simp
  have e1 : q.eval 1 = MvPolynomial.eval y p := by
    rw [cvx73538_eval]; simp
  have et : q.eval t = MvPolynomial.eval (s • x + t • y) p := by
    rw [cvx73538_eval]
    have hs1 : s = 1 - t := by linarith
    have hpt : x + t • (y - x) = s • x + t • y := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hs1]
      ring
    rw [hpt]
  rw [e0, e1, et] at hkey
  show MvPolynomial.eval (s • x + t • y) p ≤ a
  have hx' : MvPolynomial.eval x p ≤ a := hx
  have hy' : MvPolynomial.eval y p ≤ a := hy
  have hsa : s * a + t * a = a := by rw [← add_mul, hst, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hx' hs, mul_le_mul_of_nonneg_left hy' ht]
