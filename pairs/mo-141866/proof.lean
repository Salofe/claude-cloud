import OMAStatements.S_mo_141866

namespace OMA.Helpers
open OMA.S_mo_141866 MeasureTheory
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem sde141866_mem {T : ℝ≥0} {t : ℝ} (h0 : 0 ≤ t) (hT : t ≤ (T : ℝ)) :
    t ∈ Set.uIcc (0 : ℝ) T := by
  rw [Set.uIcc_of_le (show (0 : ℝ) ≤ T from T.2)]
  exact ⟨h0, hT⟩

theorem sde141866_ii {T : ℝ≥0} (f : ℝ → E) (hf : IntervalIntegrable f volume 0 T) {t : ℝ}
    (h0 : 0 ≤ t) (hT : t ≤ (T : ℝ)) : IntervalIntegrable f volume 0 t :=
  hf.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (sde141866_mem h0 hT))

theorem sde141866_bound {T : ℝ≥0} (f g : ℝ → E) (hf : IntervalIntegrable f volume 0 T)
    (hg : IntervalIntegrable g volume 0 T) {t : ℝ} (h0 : 0 ≤ t) (hT : t ≤ (T : ℝ)) (C : ℝ)
    (hC : ∀ s : ℝ, 0 < s → s ≤ t → ‖f s - g s‖ ≤ C) :
    ‖(∫ s in (0 : ℝ)..t, f s) - ∫ s in (0 : ℝ)..t, g s‖ ≤ C * t := by
  rw [← intervalIntegral.integral_sub (sde141866_ii f hf h0 hT) (sde141866_ii g hg h0 hT)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans ?_
  · intro s hs
    rw [Set.uIoc_of_le h0] at hs
    exact hC s hs.1 hs.2
  · rw [sub_zero, abs_of_nonneg h0]

noncomputable def sde141866Phi {T : ℝ≥0} (μ : Path T E → ℝ → E)
    (hint : ∀ x : Path T E, IntervalIntegrable (μ x) volume 0 T) (b x : Path T E) : Path T E :=
  ⟨fun t => b t + ∫ s in (0 : ℝ)..t, μ x s, by
    apply (map_continuous b).add
    have hc := intervalIntegral.continuousOn_primitive_interval' (hint x) Set.left_mem_uIcc
    exact hc.comp_continuous continuous_subtype_val
      (fun t => sde141866_mem t.2.1 t.2.2)⟩

noncomputable def sde141866Stop {T : ℝ≥0} (t : Time T) (X : Path T E) : Path T E :=
  ⟨fun u => X ⟨min u.1 t.1, le_min u.2.1 t.2.1, (min_le_left _ _).trans u.2.2⟩, by
    apply (map_continuous X).comp
    exact (continuous_subtype_val.min continuous_const).subtype_mk _⟩

end OMA.Helpers

open OMA.S_mo_141866 OMA.Helpers MeasureTheory in
open scoped NNReal in
theorem OMA.solution : type_of% @OMA.S_mo_141866.main := by
  intro E _ _ _ T L hsmall μ hint hcaus hlip
  have hLT : (L : ℝ) * T < 1 := by exact_mod_cast hsmall
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hT0 : (0 : ℝ) ≤ T := T.2
  have hlip' : ∀ b, LipschitzWith (L * T) (sde141866Phi μ hint b) := by
    intro b
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hnn : (0 : ℝ) ≤ (L * T : ℝ≥0) * dist x y := by positivity
    rw [ContinuousMap.dist_le hnn]
    intro t
    show dist (b t + ∫ s in (0 : ℝ)..t, μ x s) (b t + ∫ s in (0 : ℝ)..t, μ y s) ≤ _
    rw [dist_add_left, dist_eq_norm]
    refine (sde141866_bound (μ x) (μ y) (hint x) (hint y) t.2.1 t.2.2 (L * dist x y)
      (fun s hs hst => ?_)).trans ?_
    · rw [← dist_eq_norm]
      exact hlip x y ⟨s, hs.le, hst.trans t.2.2⟩
    · push_cast
      have := t.2.2
      have : 0 ≤ (L : ℝ) * dist x y := by positivity
      nlinarith
  have hcon : ∀ b, ContractingWith (L * T) (sde141866Phi μ hint b) := fun b => ⟨hsmall, hlip' b⟩
  let S : Path T E → Path T E := fun b => ContractingWith.fixedPoint _ (hcon b)
  have hfix : ∀ b t, S b t = b t + ∫ s in (0 : ℝ)..t, μ (S b) s := by
    intro b t
    have h := ContractingWith.fixedPoint_isFixedPt (hcon b)
    exact (congrArg (fun z : Path T E => z t) h).symm
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [Metric.continuous_iff]
    intro b ε hε
    have hK : (0 : ℝ) < 1 - ((L * T : ℝ≥0) : ℝ) := by push_cast; linarith
    refine ⟨ε * (1 - ((L * T : ℝ≥0) : ℝ)), by positivity, fun b' hb' => ?_⟩
    have hd := ContractingWith.dist_fixedPoint_fixedPoint_of_dist_le' (hcon b')
      (sde141866Phi μ hint b) (ContractingWith.fixedPoint_isFixedPt (hcon b'))
      (ContractingWith.fixedPoint_isFixedPt (hcon b)) (C := dist b' b) (fun z => by
        rw [ContinuousMap.dist_le dist_nonneg]
        intro t
        show dist (b' t + _) (b t + _) ≤ _
        rw [dist_add_right]
        exact ContinuousMap.dist_apply_le_dist t)
    calc dist (S b') (S b) ≤ dist b' b / (1 - ((L * T : ℝ≥0) : ℝ)) := hd
      _ < ε := by rw [div_lt_iff₀ hK]; exact hb'
  · intro x y t hxy
    set X := S x
    set Y := S y
    have hd : dist (sde141866Stop t X) (sde141866Stop t Y) ≤
        (L : ℝ) * T * dist (sde141866Stop t X) (sde141866Stop t Y) := by
      have hnn : (0 : ℝ) ≤ (L : ℝ) * T * dist (sde141866Stop t X) (sde141866Stop t Y) := by
        positivity
      rw [ContinuousMap.dist_le hnn]
      intro u
      set m : Time T := ⟨min u.1 t.1, le_min u.2.1 t.2.1, (min_le_left _ _).trans u.2.2⟩ with hm
      have hmt : m ≤ t := min_le_right _ _
      show dist (X m) (Y m) ≤ _
      rw [hfix x m, hfix y m, hxy m hmt, dist_add_left, dist_eq_norm]
      refine (sde141866_bound (μ X) (μ Y) (hint X) (hint Y) m.2.1 m.2.2
        (L * dist (sde141866Stop t X) (sde141866Stop t Y)) (fun s hs hsm => ?_)).trans ?_
      · have hsT : s ∈ Time T := ⟨hs.le, hsm.trans m.2.2⟩
        have hst : s ≤ t.1 := hsm.trans hmt
        have hpX : Past ⟨s, hsT⟩ X (sde141866Stop t X) := by
          intro r hr
          show X r = X ⟨min r.1 t.1, le_min r.2.1 t.2.1, (min_le_left _ _).trans r.2.2⟩
          congr 1
          exact Subtype.ext (min_eq_left ((show r.1 ≤ s from hr).trans hst)).symm
        have hpY : Past ⟨s, hsT⟩ Y (sde141866Stop t Y) := by
          intro r hr
          show Y r = Y ⟨min r.1 t.1, le_min r.2.1 t.2.1, (min_le_left _ _).trans r.2.2⟩
          congr 1
          exact Subtype.ext (min_eq_left ((show r.1 ≤ s from hr).trans hst)).symm
        rw [hcaus X _ ⟨s, hsT⟩ hpX, hcaus Y _ ⟨s, hsT⟩ hpY, ← dist_eq_norm]
        exact hlip _ _ ⟨s, hsT⟩
      · have := m.2.2
        have : 0 ≤ (L : ℝ) * dist (sde141866Stop t X) (sde141866Stop t Y) := by positivity
        nlinarith
    have h0 : dist (sde141866Stop t X) (sde141866Stop t Y) = 0 := by
      have := dist_nonneg (x := sde141866Stop t X) (y := sde141866Stop t Y)
      nlinarith
    intro s hs
    have key : sde141866Stop t X s = sde141866Stop t Y s :=
      congrArg (fun z : Path T E => z s) (dist_eq_zero.mp h0)
    have eX : sde141866Stop t X s = X s := by
      show X _ = X s
      congr 1
      exact Subtype.ext (min_eq_left hs)
    have eY : sde141866Stop t Y s = Y s := by
      show Y _ = Y s
      congr 1
      exact Subtype.ext (min_eq_left hs)
    rw [← eX, ← eY]
    exact key
  · intro b x
    constructor
    · intro h
      apply ContractingWith.fixedPoint_unique (hcon b)
      apply ContinuousMap.ext
      intro t
      exact (h t).symm
    · rintro rfl t
      exact hfix b t
