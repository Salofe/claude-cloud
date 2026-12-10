import OMAStatements.S_mo_401862

namespace OMA.Helpers

open Matrix OMA.S_mo_401862

theorem m401_gram {n : ℕ} (A C : Fin n → Fin n → ℂ) (θ : Fin n → ℝ) :
    gramDeterminant A C θ = determinantMagnitude A * determinantMagnitude C := by
  unfold gramDeterminant determinantMagnitude
  simp only
  rw [det_mul, det_conjTranspose, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [det_mul, det_mul, Complex.normSq_mul, Complex.normSq_mul]
  have hph : Complex.normSq (phaseMatrix θ).det = 1 := by
    unfold phaseMatrix
    rw [det_diagonal, map_prod]
    apply Finset.prod_eq_one
    intro i _
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal]
    simp
  rw [hph, mul_one]

end OMA.Helpers

open Matrix MeasureTheory ProbabilityTheory OMA.S_mo_401862 in
theorem OMA.solution : type_of% @OMA.S_mo_401862.main := by
  intro n Ω _ μ _ A C θ hA hC a c mul
  have hdm : Measurable (fun B : Fin n → Fin n → ℂ => determinantMagnitude B) := by
    apply Continuous.measurable
    unfold determinantMagnitude
    exact Complex.continuous_normSq.comp
      (Continuous.matrix_det (A := fun B : Fin n → Fin n → ℂ => Matrix.of B) continuous_id)
  have ha : Measurable a := hdm.comp hA
  have hc : Measurable c := hdm.comp hC
  have hmul : Measurable mul := (continuous_fst.mul continuous_snd).measurable
  have heq : (fun ω => gramDeterminant (A ω) (C ω) (θ ω)) = mul ∘ (fun ω => (a ω, c ω)) := by
    funext ω
    simp only [Function.comp_apply, mul, a, c, OMA.Helpers.m401_gram]
  have h1 : Measure.map (fun ω => gramDeterminant (A ω) (C ω) (θ ω)) μ =
      Measure.map mul (Measure.map (fun ω => (a ω, c ω)) μ) := by
    rw [heq, Measure.map_map hmul (ha.prodMk hc)]
  refine ⟨h1, fun hind => ?_⟩
  rw [h1]
  have hind' : IndepFun a c μ := hind.comp hdm hdm
  rw [(indepFun_iff_map_prod_eq_prod_map_map ha.aemeasurable hc.aemeasurable).mp hind']
