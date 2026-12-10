import OMAStatements.S_mo_214610
import Mathlib

/-! Disproof of the MathOverflow 214610 guess as formalized: an integer valued Hoelder roof over a
Sturmian (irrational rotation) measure is not cohomologous to a rational constant, yet the time one
map keeps the fractional part of the height invariant, so it is not ergodic. -/

namespace OMA.Helpers

open MeasureTheory OMA.S_mo_214610

noncomputable def m214a : ℝ := Real.sqrt 2 - 1

lemma m214a_irr : Irrational m214a := by
  have := irrational_sqrt_two.sub_intCast 1
  simpa [m214a] using this

lemma m214a_pos : 0 < m214a := by
  have h1 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h2 := Real.sqrt_nonneg 2
  unfold m214a; nlinarith

lemma m214a_lt : m214a < 1 := by
  have h1 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h2 := Real.sqrt_nonneg 2
  unfold m214a; nlinarith

noncomputable def m214V (x : UnitAddCircle) : ℝ := (AddCircle.equivIco 1 0 x : ℝ)

lemma m214V_coe (t : ℝ) : m214V (t : UnitAddCircle) = Int.fract t := by
  have := AddCircle.coe_equivIco_mk_apply (p := (1:ℝ)) t
  simpa [m214V] using this

lemma m214V_meas : Measurable m214V :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

noncomputable def m214e (x : UnitAddCircle) : Fin 2 := if m214V x + m214a < 1 then 0 else 1

lemma m214e_meas : Measurable m214e := by
  unfold m214e
  exact Measurable.ite (measurableSet_lt (m214V_meas.add_const _) measurable_const)
    measurable_const measurable_const

lemma m214K_real (t : ℝ) :
    m214V ((t : UnitAddCircle) + (m214a : UnitAddCircle)) =
      m214V t + m214a - ((m214e t).val : ℝ) := by
  rw [← AddCircle.coe_add]
  unfold m214e
  rw [m214V_coe, m214V_coe]
  have hf := Int.floor_add_fract t
  have h0 := Int.fract_nonneg t
  have h1 := Int.fract_lt_one t
  have ha := m214a_pos
  have hb := m214a_lt
  split_ifs with h
  · simp only [Fin.val_zero, Nat.cast_zero, sub_zero]
    rw [Int.fract_eq_iff]
    refine ⟨by linarith, h, ⌊t⌋, by linarith⟩
  · simp only [Fin.val_one, Nat.cast_one]
    rw [Int.fract_eq_iff]
    refine ⟨by linarith, by linarith, ⌊t⌋ + 1, by push_cast; linarith⟩

lemma m214K (x : UnitAddCircle) :
    m214V (x + (m214a : UnitAddCircle)) = m214V x + m214a - ((m214e x).val : ℝ) := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact m214K_real t

noncomputable def m214R (x : UnitAddCircle) : UnitAddCircle := x + (m214a : UnitAddCircle)

lemma m214R_meas : Measurable m214R := (continuous_add_const _).measurable

noncomputable def m214pi (x : UnitAddCircle) : ℕ → Fin 2 := fun n => m214e (m214R^[n] x)

lemma m214pi_meas : Measurable m214pi :=
  measurable_pi_lambda _ (fun n => m214e_meas.comp (m214R_meas.iterate n))

lemma m214_semi (x : UnitAddCircle) : shift (m214pi x) = m214pi (m214R x) := by
  funext n
  simp [shift, m214pi, Function.iterate_succ_apply]

lemma m214_shift_meas : Measurable (shift : (ℕ → Fin 2) → ℕ → Fin 2) :=
  measurable_pi_lambda _ (fun n => measurable_pi_apply (n + 1))

lemma m214_volprob : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

noncomputable def m214mu : Measure (ℕ → Fin 2) := Measure.map m214pi volume

lemma m214mu_prob : IsProbabilityMeasure m214mu := by
  haveI := m214_volprob
  exact Measure.isProbabilityMeasure_map m214pi_meas.aemeasurable

lemma m214R_erg : Ergodic m214R volume := by
  have h : addOrderOf (m214a : UnitAddCircle) = 0 := by
    rw [addOrderOf_eq_zero_iff, AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div]
    rintro ⟨q, hq⟩
    exact m214a_irr.ne_rat q (by simpa using hq.symm)
  exact AddCircle.ergodic_add_right.2 h

lemma m214_erg : Ergodic shift m214mu :=
  (m214pi_meas.measurePreserving volume).ergodic_of_ergodic_semiconj m214R_erg m214_shift_meas
    (fun x => (m214_semi x).symm)

noncomputable def m214f (a : ℕ → Fin 2) : ℝ := 1 + ((a 0).val : ℝ)

lemma m214_holder : IsHolder m214f := by
  refine ⟨1, 1/2, by norm_num, by norm_num, fun x y n h => ?_⟩
  cases n with
  | zero =>
    have hx : ((x 0).val : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp (x 0).isLt
    have hy : ((y 0).val : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp (y 0).isLt
    have hx0 : (0:ℝ) ≤ ((x 0).val : ℝ) := Nat.cast_nonneg _
    have hy0 : (0:ℝ) ≤ ((y 0).val : ℝ) := Nat.cast_nonneg _
    simp only [m214f, pow_zero, mul_one]
    rw [abs_le]; constructor <;> linarith
  | succ m =>
    have h0 := h 0 (Nat.succ_pos m)
    simp only [m214f, h0, sub_self, abs_zero]
    positivity

lemma m214_pos (a : ℕ → Fin 2) : 0 < m214f a := by
  unfold m214f; positivity

lemma m214_atan_int (G : UnitAddCircle → ℝ) (hG : Measurable G) :
    Integrable (fun x => Real.arctan (G x)) volume := by
  haveI := m214_volprob
  refine Integrable.of_bound (Real.continuous_arctan.measurable.comp hG).aestronglyMeasurable
    (Real.pi / 2) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_le]
  have h1 := Real.arctan_lt_pi_div_two (G x)
  have h2 := Real.neg_pi_div_two_lt_arctan (G x)
  constructor <;> linarith

lemma m214_notcoh : ¬ ∃ c : ℚ, CohomologousToConst m214mu m214f (c : ℝ) := by
  haveI := m214_volprob
  rintro ⟨c, u, hu, hae⟩
  have h1 : ∀ᵐ x ∂(volume : Measure UnitAddCircle),
      m214f (m214pi x) = c + u (shift (m214pi x)) - u (m214pi x) :=
    ae_of_ae_map m214pi_meas.aemeasurable hae
  set κ : ℝ := 1 + m214a - c with hκdef
  have hκ : κ ≠ 0 := by
    intro h0
    apply m214a_irr.ne_rat (c - 1)
    push_cast; linarith
  set G : UnitAddCircle → ℝ := fun x => (u (m214pi x) + m214V x) / κ with hGdef
  have hGm : Measurable G := ((hu.comp m214pi_meas).add m214V_meas).div_const κ
  have hG : ∀ᵐ x ∂(volume : Measure UnitAddCircle), G (m214R x) = G x + 1 := by
    filter_upwards [h1] with x hx
    rw [m214_semi] at hx
    simp only [m214R] at hx
    have hK := m214K x
    have he : m214pi x 0 = m214e x := rfl
    simp only [m214f, he] at hx
    simp only [hGdef]
    rw [div_add_one hκ]
    congr 1
    simp only [m214R]
    rw [hK]
    linarith
  have hint1 := m214_atan_int G hGm
  have hint2 := m214_atan_int (fun x => G (m214R x)) (hGm.comp m214R_meas)
  have hI : ∫ x, Real.arctan (G (m214R x)) ∂(volume : Measure UnitAddCircle) =
      ∫ x, Real.arctan (G x) ∂(volume : Measure UnitAddCircle) :=
    integral_add_right_eq_self (fun x => Real.arctan (G x)) (m214a : UnitAddCircle)
  have hpos : ∀ᵐ x ∂(volume : Measure UnitAddCircle),
      0 < Real.arctan (G (m214R x)) - Real.arctan (G x) := by
    filter_upwards [hG] with x hx
    rw [hx]
    have := Real.arctan_strictMono (lt_add_one (G x))
    linarith
  have hzero : ∫ x, (Real.arctan (G (m214R x)) - Real.arctan (G x)) ∂(volume : Measure UnitAddCircle)
      = 0 := by
    rw [integral_sub hint2 hint1, hI, sub_self]
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae (hpos.mono fun x hx => le_of_lt hx)
    (hint2.sub hint1)).1 hzero
  have hF : ∀ᵐ x ∂(volume : Measure UnitAddCircle), False := by
    filter_upwards [hae0, hpos] with x hx1 hx2
    simp only [Pi.zero_apply] at hx1
    linarith
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at hF
  exact IsProbabilityMeasure.ne_zero _ hF

lemma m214_birk (n : ℕ) (a : ℕ → Fin 2) :
    birkhoffS m214f n a = ((∑ i ∈ Finset.range n, (1 + (shift^[i] a 0).val) : ℕ) : ℝ) := by
  simp [birkhoffS, m214f]

lemma m214_fract (p : (ℕ → Fin 2) × ℝ) : Int.fract (timeOne m214f p).2 = Int.fract p.2 := by
  unfold timeOne
  split_ifs with h
  · have key : ∀ (t : ℝ) (m : ℕ), Int.fract (t + 1 - (m : ℝ)) = Int.fract t := by
      intro t m
      rw [show t + 1 - (m : ℝ) = t + ((1 - (m : ℤ) : ℤ) : ℝ) by push_cast; ring, Int.fract_add_intCast]
    simp only [m214_birk]
    exact key _ _
  · rfl

lemma m214_noterg (μ : Measure (ℕ → Fin 2)) [IsProbabilityMeasure μ] :
    ¬ Ergodic (timeOne m214f) (suspMeasure μ m214f) := by
  intro h
  set s : Set ((ℕ → Fin 2) × ℝ) := {p | Int.fract p.2 < 1/2} with hsdef
  have hs : MeasurableSet s :=
    measurableSet_lt (measurable_fract.comp measurable_snd) measurable_const
  have hinv : timeOne m214f ⁻¹' s = s := by
    ext p; simp only [hsdef, Set.mem_preimage, Set.mem_ofPred_eq, m214_fract]
  have hfge : ∀ a, 1 ≤ m214f a := fun a => by unfold m214f; simp
  rcases h.toPreErgodic.ae_mem_or_ae_notMem hs hinv with h1 | h1
  · have h2 : suspMeasure μ m214f sᶜ = 0 :=
      measure_eq_zero_iff_ae_notMem.2 (h1.mono fun p hp hc => hc hp)
    rw [suspMeasure, Measure.restrict_apply hs.compl] at h2
    have hsub : (Set.univ : Set (ℕ → Fin 2)) ×ˢ Set.Ico (1/2 : ℝ) 1 ⊆ sᶜ ∩ suspSet m214f := by
      rintro ⟨a, t⟩ ⟨-, ht1, ht2⟩
      have hft : Int.fract t = t := Int.fract_eq_self.2 ⟨by linarith, ht2⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [hsdef, Set.mem_compl_iff, Set.mem_ofPred_eq, hft, not_lt]; exact ht1
      · show 0 ≤ t; linarith
      · show t ≤ m214f a; linarith [hfge a]
    have h3 := measure_mono_null hsub h2
    rw [Measure.prod_prod, Real.volume_Ico, measure_univ, one_mul,
      ENNReal.ofReal_eq_zero] at h3
    linarith
  · have h2 : suspMeasure μ m214f s = 0 := measure_eq_zero_iff_ae_notMem.2 h1
    rw [suspMeasure, Measure.restrict_apply hs] at h2
    have hsub : (Set.univ : Set (ℕ → Fin 2)) ×ˢ Set.Ico (0 : ℝ) (1/2) ⊆ s ∩ suspSet m214f := by
      rintro ⟨a, t⟩ ⟨-, ht1, ht2⟩
      have hft : Int.fract t = t := Int.fract_eq_self.2 ⟨ht1, by linarith⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [hsdef, Set.mem_ofPred_eq, hft]; exact ht2
      · show 0 ≤ t; linarith
      · show t ≤ m214f a; linarith [hfge a]
    have h3 := measure_mono_null hsub h2
    rw [Measure.prod_prod, Real.volume_Ico, measure_univ, one_mul,
      ENNReal.ofReal_eq_zero] at h3
    linarith

end OMA.Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_214610.main) := by
  intro h
  haveI := OMA.Helpers.m214mu_prob
  exact OMA.Helpers.m214_noterg OMA.Helpers.m214mu
    (h 2 OMA.Helpers.m214mu OMA.Helpers.m214f OMA.Helpers.m214mu_prob OMA.Helpers.m214_erg
      OMA.Helpers.m214_holder OMA.Helpers.m214_pos OMA.Helpers.m214_notcoh)

