import OMAStatements.S_mo_219705

namespace OMA.Helpers

open MeasureTheory Set

theorem mo219705_term (m c : ℝ) (hm : 1 ≤ m) :
    (∫ t : ℝ in Ici 1, (if m ≤ t then c else 0) * t ^ (-2 : ℝ)) = c * m⁻¹ := by
  have hm0 : 0 < m := by linarith
  have hfun : (fun t : ℝ => (if m ≤ t then c else 0) * t ^ (-2 : ℝ)) =
      (Ici m).indicator (fun t => c * t ^ (-2 : ℝ)) := by
    funext t
    by_cases h : m ≤ t
    · simp [h]
    · simp [h]
  rw [hfun, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    Ici_inter_Ici, max_eq_left hm, integral_Ici_eq_integral_Ioi, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) hm0]
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  ring

theorem mo219705_int (m c : ℝ) (hm : 1 ≤ m) :
    IntegrableOn (fun t : ℝ => (if m ≤ t then c else 0) * t ^ (-2 : ℝ)) (Ici 1) := by
  have hm0 : 0 < m := by linarith
  have hfun : (fun t : ℝ => (if m ≤ t then c else 0) * t ^ (-2 : ℝ)) =
      (Ici m).indicator (fun t => c * t ^ (-2 : ℝ)) := by
    funext t
    by_cases h : m ≤ t
    · simp [h]
    · simp [h]
  rw [hfun]
  apply IntegrableOn.indicator _ measurableSet_Ici
  have h1 : IntegrableOn (fun t : ℝ => c * t ^ (-2 : ℝ)) (Ici m) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num) hm0).const_mul c
  have h2 : IntegrableOn (fun t : ℝ => c * t ^ (-2 : ℝ)) (Icc 1 m) := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.rpow_const continuousOn_id
    intro x hx
    left
    exact ne_of_gt (lt_of_lt_of_le one_pos hx.1)
  have : Ici (1 : ℝ) ⊆ Icc 1 m ∪ Ici m := by
    intro x hx
    by_cases h : x ≤ m
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr (le_of_lt (not_le.mp h))
  exact (h2.union h1).mono_set this

end OMA.Helpers

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_219705.main := by
  intro P hP
  have hge : ∀ S ∈ P.powerset, (1 : ℝ) ≤ ((∏ p ∈ S, p : ℕ) : ℝ) := by
    intro S hS
    have : 1 ≤ ∏ p ∈ S, p := by
      apply Finset.one_le_prod'
      intro p hp
      exact (hP p (Finset.mem_powerset.mp hS hp)).one_lt.le
    exact_mod_cast this
  rw [integral_finsetSum _ (fun S hS =>
    OMA.Helpers.mo219705_int _ _ (hge S hS))]
  rw [Finset.sum_congr rfl (fun S hS => OMA.Helpers.mo219705_term _ _ (hge S hS))]
  have hprod := Finset.prod_add (fun p : ℕ => -((p : ℝ))⁻¹) (fun _ => (1 : ℝ)) P
  simp only [Finset.prod_const_one, mul_one] at hprod
  have e : ∏ p ∈ P, (1 - (p : ℝ)⁻¹) = ∏ p ∈ P, (-((p : ℝ))⁻¹ + 1) := by
    apply Finset.prod_congr rfl
    intro p _
    ring
  rw [e, hprod]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.prod_neg, Nat.cast_prod, Finset.prod_inv_distrib]
