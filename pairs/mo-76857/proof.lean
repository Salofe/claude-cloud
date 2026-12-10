import OMAStatements.S_mo_76857
import Mathlib

/-! Chebyshev's inequality for the empirical mean `S` of `N` independent copies of the indicator
`h ∈ {0, 1}`: `E S = E h`, and by independence of the coordinates under the product measure
`Var S = Var h / N ≤ 1 / (4 N)` (Popoviciu). The sample space is finite with all sets measurable. -/

open MeasureTheory ProbabilityTheory OMA.S_mo_76857

theorem OMA.solution : type_of% @OMA.S_mo_76857.main := by
  intro V _ G x y p hp N hN ε hε
  classical
  set μ := deletionLaw p hp with hμ
  set ν := Measure.pi (fun _ : Fin N => μ) with hν
  have hprob : IsProbabilityMeasure μ := by rw [hμ]; infer_instance
  set h : (Sym2 V → Bool) → ℝ := fun a => hit (retained G a) x y with hh
  have hb : ∀ a, h a ∈ Set.Icc (0 : ℝ) 1 := by
    intro a
    simp only [hh, hit]
    split_ifs <;> norm_num
  have hmeas : Measurable h := measurable_of_countable h
  have hmem : MemLp h 2 μ :=
    memLp_of_bounded (Filter.Eventually.of_forall hb) hmeas.aestronglyMeasurable 2
  set X : (Fin N → Sym2 V → Bool) → ℝ := ∑ i, fun ω => h (ω i) with hX
  have hXapp : ∀ ω, X ω = ∑ i, h (ω i) := fun ω => by simp [hX, Finset.sum_apply]
  set S : (Fin N → Sym2 V → Bool) → ℝ := fun ω => (N : ℝ)⁻¹ * X ω with hS
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hSmeas : Measurable S := measurable_of_countable S
  have hSb : ∀ ω, S ω ∈ Set.Icc (0 : ℝ) 1 := by
    intro ω
    show (N : ℝ)⁻¹ * X ω ∈ _
    rw [hXapp]
    have h0 : 0 ≤ ∑ i, h (ω i) := Finset.sum_nonneg (fun i _ => (hb _).1)
    have h1 : ∑ i, h (ω i) ≤ N := by
      calc ∑ i, h (ω i) ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (hb _).2)
        _ = N := by simp
    constructor
    · positivity
    · rw [inv_mul_le_iff₀ hNpos, mul_one]; exact h1
  have hSmem : MemLp S 2 ν :=
    memLp_of_bounded (Filter.Eventually.of_forall hSb) hSmeas.aestronglyMeasurable 2
  have hcoord : ∀ i, ∫ ω, h (ω i) ∂ν = ∫ a, h a ∂μ := by
    intro i
    have e := integral_map (μ := ν) (φ := fun ω : Fin N → Sym2 V → Bool => ω i)
      (measurable_pi_apply i).aemeasurable (f := h)
      (by rw [(measurePreserving_eval (fun _ : Fin N => μ) i).map_eq]
          exact hmeas.aestronglyMeasurable)
    rw [← e]
    congr 1
    exact (measurePreserving_eval (fun _ : Fin N => μ) i).map_eq
  have hmean : ∫ ω, S ω ∂ν = ∫ a, h a ∂μ := by
    have e1 : (fun ω => S ω) = fun ω => (N : ℝ)⁻¹ * ∑ i, h (ω i) := by
      funext ω; show (N : ℝ)⁻¹ * X ω = _; rw [hXapp]
    rw [e1, integral_const_mul, integral_finsetSum]
    · rw [Finset.sum_congr rfl (fun i _ => hcoord i), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hNpos.ne']
    · intro i _
      exact (hmem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N => μ) i)).integrable
          one_le_two
  have hvarX : Var[X; ν] = ∑ _i : Fin N, Var[h; μ] := variance_sum_pi (μ := fun _ : Fin N => μ) (X := fun _ => h) (fun _ => hmem)
  have hvarh : Var[h; μ] ≤ 1 / 4 := by
    have := variance_le_sq_of_bounded (μ := μ) (Filter.Eventually.of_forall hb) hmeas.aemeasurable
    norm_num at this ⊢; linarith
  have hvarS : Var[S; ν] ≤ 1 / (4 * N) := by
    rw [hS, variance_const_mul, hvarX]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_eq_mul_inv, one_mul, mul_inv]
    have : (N : ℝ)⁻¹ ^ 2 * (N * Var[h; μ]) = (N : ℝ)⁻¹ * Var[h; μ] := by
      field_simp
    rw [this, mul_comm (4 : ℝ)⁻¹]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hset : {ω : Fin N → Sym2 V → Bool | ε ≤ |(∑ i, hit (retained G (ω i)) x y) / (N : ℝ) -
      ∫ a, hit (retained G a) x y ∂deletionLaw p hp|} =
      {ω | ε ≤ |S ω - ∫ ω, S ω ∂ν|} := by
    rw [hmean]
    ext ω
    simp only [Set.mem_setOf_eq, hS, hXapp, hh, div_eq_inv_mul, hμ]
  rw [hset]
  refine le_trans (meas_ge_le_variance_div_sq hSmem hε) (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_iff₀ (by positivity)]
  calc Var[S; ν] ≤ 1 / (4 * N) := hvarS
    _ = 1 / (4 * N * ε ^ 2) * ε ^ 2 := by field_simp
