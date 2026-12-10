import OMAStatements.S_mo_69164
import Mathlib

/-!
Proof idea (perturbed maximum principle). Let `F = ∑ g_i²` (so `0 ≤ F ≤ n`) and, for `ε > 0`,
`U x = F x - ε ‖x‖²`. `U` attains a global maximum at some `x*` (compactness of a large ball).
Along each axis `h(t) = U (x* + t e_j)` has a global maximum at `0`, hence `h''(0) ≤ 0`
(second derivative test). Since `h''(0) = ∑_i (2 φ_i'(0)² + 2 g_i(x*) φ_i''(0)) - 2ε`, summing over
`j` and using the equation gives `F x* ≤ ε d`, so `F y ≤ ε (d + ‖y‖²)` for every `y` and `ε`.
Hence `F = 0` and every `g_i` vanishes.
-/

open Filter Topology

namespace OMA.Helpers

theorem pde69164_second_deriv_nonpos {h : ℝ → ℝ} (hmax : ∀ t, h t ≤ h 0)
    (hc : ContinuousAt h 0) : deriv (deriv h) 0 ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hloc : IsLocalMax h 0 := Filter.Eventually.of_forall hmax
  have hd0 : deriv h 0 = 0 := hloc.deriv_eq_zero
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hd0 hc
  have heq : h =ᶠ[𝓝 0] fun _ => h 0 := hmin.mono fun t ht => le_antisymm (hmax t) ht
  have h2 : deriv h =ᶠ[𝓝 0] deriv (fun _ : ℝ => h 0) := heq.deriv
  have h3 : deriv (deriv h) 0 = deriv (deriv (fun _ : ℝ => h 0)) 0 := h2.deriv_eq
  simp at h3
  linarith

/-- First and second derivative of `φ²` for a `C²` function. -/
theorem pde69164_sq_derivs {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (t : ℝ) :
    HasDerivAt (fun s => φ s ^ 2) (2 * φ t * deriv φ t) t ∧
    HasDerivAt (fun s => 2 * φ s * deriv φ s)
      (2 * deriv φ t * deriv φ t + 2 * φ t * deriv (deriv φ) t) t := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hd' : Differentiable ℝ (deriv φ) := by
    have := hφ.differentiable_iteratedDeriv 1 (by norm_num)
    simpa [iteratedDeriv_one] using this
  constructor
  · exact ((hd t).hasDerivAt.pow 2).congr_deriv (by first | ring | (norm_num; ring) | norm_num)
  · exact ((hd t).hasDerivAt.const_mul 2).mul (hd' t).hasDerivAt

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_69164.main := by
  intro n d g hg hbd heq i y
  set F : EuclideanSpace ℝ (Fin d) → ℝ := fun x => ∑ k, g k x ^ 2 with hF
  have hF0 : ∀ x, 0 ≤ F x := fun x => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hFn : ∀ x, F x ≤ n := by
    intro x
    have : ∀ k, g k x ^ 2 ≤ 1 := fun k => by
      have := hbd k x; nlinarith [this.1, this.2]
    calc F x ≤ ∑ _k : Fin n, (1 : ℝ) := Finset.sum_le_sum fun k _ => this k
      _ = n := by simp
  have hFc : Continuous F := continuous_finsetSum _ fun k _ => ((hg k).continuous).pow 2
  -- key bound: for every ε > 0, F y ≤ ε (d + ‖y‖²)
  have key : ∀ ε : ℝ, 0 < ε → F y ≤ ε * (d + ‖y‖ ^ 2) := by
    intro ε hε
    set U : EuclideanSpace ℝ (Fin d) → ℝ := fun x => F x - ε * ‖x‖ ^ 2 with hU
    have hUc : Continuous U := hFc.sub (continuous_const.mul (continuous_norm.pow 2))
    -- a ball outside which U < 0
    set ρ : ℝ := Real.sqrt ((n + 1) / ε) with hρ
    have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
    have hKc : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ) :=
      isCompact_closedBall _ _
    obtain ⟨xs, hxsK, hxsmax⟩ := hKc.exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self hρ0⟩ hUc.continuousOn
    have hU0 : 0 ≤ U 0 := by simp [hU, hF0]
    have hglob : ∀ z, U z ≤ U xs := by
      intro z
      by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ
      · exact hxsmax hz
      · have hz' : ρ < ‖z‖ := by simpa using hz
        have hsq : ρ ^ 2 = (n + 1) / ε := Real.sq_sqrt (by positivity)
        have : ρ ^ 2 < ‖z‖ ^ 2 := by nlinarith
        have h1 : ε * ‖z‖ ^ 2 > n + 1 := by
          have := mul_lt_mul_of_pos_left this hε
          rw [hsq, mul_div_cancel₀ _ hε.ne'] at this
          linarith
        have h2 : U z < 0 := by simp only [hU]; linarith [hFn z]
        have h3 : U 0 ≤ U xs := hxsmax (Metric.mem_closedBall_self hρ0)
        linarith
    -- second derivative along each axis
    have haxis : ∀ j : Fin d,
        ∑ k, g k xs * iteratedDeriv 2
          (fun t : ℝ => g k (xs + t • EuclideanSpace.single j (1 : ℝ))) 0 ≤ ε := by
      intro j
      set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j (1 : ℝ) with he
      have he1 : ‖e‖ = 1 := by simp [he]
      set φ : Fin n → ℝ → ℝ := fun k t => g k (xs + t • e) with hφ
      have hφc : ∀ k, ContDiff ℝ 2 (φ k) := fun k =>
        (hg k).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
      set B : ℝ := inner ℝ xs e with hB
      set h : ℝ → ℝ := fun t => U (xs + t • e) with hh
      have hhform : h = fun t => ∑ k, φ k t ^ 2 - ε * (‖xs‖ ^ 2 + 2 * t * B + t ^ 2) := by
        funext t
        simp only [hh, hU, hF, hφ]
        congr 2
        rw [norm_add_sq_real, inner_smul_right, norm_smul, he1, Real.norm_eq_abs, mul_one,
          sq_abs]
        ring
      set D1 : ℝ → ℝ := fun t => ∑ k, 2 * φ k t * deriv (φ k) t - ε * (2 * B + 2 * t) with hD1
      have hd1 : ∀ t, HasDerivAt h (D1 t) t := by
        intro t
        rw [hhform]
        have hs : HasDerivAt (fun s => ∑ k, φ k s ^ 2) (∑ k, 2 * φ k t * deriv (φ k) t) t :=
          HasDerivAt.fun_sum fun k _ => (pde69164_sq_derivs (hφc k) t).1
        have hp : HasDerivAt (fun s : ℝ => ‖xs‖ ^ 2 + 2 * s * B + s ^ 2) (2 * B + 2 * t) t := by
          exact (((((hasDerivAt_id t).const_mul 2).mul_const B).const_add (‖xs‖ ^ 2)).add
            ((hasDerivAt_id t).pow 2)).congr_deriv
            (by simp only [id]; first | ring | (simp; ring) | (norm_num; ring) | simp)
        exact hs.sub (hp.const_mul ε)
      have hderiv : deriv h = D1 := funext fun t => (hd1 t).deriv
      have hd2 : HasDerivAt D1
          (∑ k, (2 * deriv (φ k) 0 * deriv (φ k) 0 + 2 * φ k 0 * deriv (deriv (φ k)) 0) -
            ε * 2) 0 := by
        have hs := HasDerivAt.fun_sum (u := Finset.univ)
          (fun k _ => (pde69164_sq_derivs (hφc k) 0).2)
        have hp : HasDerivAt (fun s : ℝ => ε * (2 * B + 2 * s)) (ε * 2) 0 := by
          exact ((((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * B)).const_mul ε).congr_deriv
            (by first | ring | (simp; ring) | simp)
        exact hs.sub hp
      have hmax : ∀ t, h t ≤ h 0 := by
        intro t
        simp only [hh, zero_smul, add_zero]
        exact hglob _
      have hcont : ContinuousAt h 0 := (hd1 0).continuousAt
      have hneg := pde69164_second_deriv_nonpos hmax hcont
      rw [hderiv, hd2.deriv] at hneg
      have hsq : 0 ≤ ∑ k, 2 * deriv (φ k) 0 * deriv (φ k) 0 :=
        Finset.sum_nonneg fun k _ => by nlinarith [sq_nonneg (deriv (φ k) 0)]
      have hφ0 : ∀ k, φ k 0 = g k xs := fun k => by simp [hφ]
      have hit : ∀ k, iteratedDeriv 2 (fun t : ℝ => g k (xs + t • e)) 0 =
          deriv (deriv (φ k)) 0 := by
        intro k
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      simp only [hit, ← hφ0]
      rw [Finset.sum_add_distrib] at hneg
      have : ∑ k, 2 * φ k 0 * deriv (deriv (φ k)) 0 =
          2 * ∑ k, φ k 0 * deriv (deriv (φ k)) 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      linarith
    -- sum over axes
    have hsumj : ∑ k, g k xs * OMA.S_mo_69164.lap (g k) xs ≤ ε * d := by
      simp only [OMA.S_mo_69164.lap, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ j : Fin d, ∑ k, g k xs * iteratedDeriv 2
            (fun t : ℝ => g k (xs + t • EuclideanSpace.single j (1 : ℝ))) 0
          ≤ ∑ _j : Fin d, ε := Finset.sum_le_sum fun j _ => haxis j
        _ = ε * d := by simp [mul_comm]
    rw [heq xs] at hsumj
    have hFxs : F xs ≤ ε * d := hsumj
    have := hglob y
    simp only [hU] at this
    have hn : 0 ≤ ε * ‖xs‖ ^ 2 := by positivity
    nlinarith
  -- conclude
  have hFy : F y ≤ 0 := by
    by_contra hpos
    push Not at hpos
    set M : ℝ := d + ‖y‖ ^ 2 + 1 with hM
    have hM0 : 0 < M := by positivity
    have := key (F y / (2 * M)) (by positivity)
    have h2 : F y / (2 * M) * (d + ‖y‖ ^ 2) ≤ F y / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hFy0 : F y = 0 := le_antisymm hFy (hF0 y)
  have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (g k y))).mp hFy0 i
    (Finset.mem_univ i)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsum0
