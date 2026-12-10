import OMAStatements.S_mo_359939

namespace OMA.Helpers

open OMA.S_mo_359939

/-- `u(x, y) = -2 x`, whose d-bar derivative is the constant `-1`. -/
noncomputable def mo359939U : Coeff := fun p => ((-2 * p.1 : ℝ) : ℂ)

theorem mo359939_smoothU : Smooth mo359939U := by
  unfold Smooth mo359939U
  show ContDiff ℝ ⊤ (fun p : ℝ × ℝ => Complex.ofRealCLM (-2 * p.1))
  exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)

theorem mo359939_dbU : db mo359939U = fun _ => -1 := by
  funext p
  have h1 : dx mo359939U p = -2 := by
    unfold dx mo359939U
    have : HasDerivAt (fun t : ℝ => ((-2 * t : ℝ) : ℂ)) ((-2 : ℝ) : ℂ) p.1 := by
      have := ((hasDerivAt_id p.1).const_mul (-2 : ℝ)).ofReal_comp
      simpa using this
    rw [this.deriv]
    push_cast; ring
  have h2 : dy mo359939U p = 0 := by
    unfold dy mo359939U
    simp
  unfold db
  rw [h1, h2]
  ring

theorem mo359939_harm_const (c : ℂ) : Harm (fun _ => c) := by
  refine ⟨contDiff_const, fun p => ?_⟩
  simp [dx, dy]

theorem mo359939_exact_neg1 : ExactForm (fun _ => -1) := ⟨mo359939U, mo359939_smoothU, mo359939_dbU⟩

theorem mo359939_exact_zero : ExactForm (fun _ => 0) := by
  refine ⟨fun _ => 0, contDiff_const, ?_⟩
  funext p
  simp [db, dx, dy]

end OMA.Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359939.main) := by
  have hs0 : OMA.S_mo_359939.Smooth (fun _ => (0 : ℂ)) := contDiff_const
  rintro (h | h)
  · obtain ⟨eh, -, huniq⟩ := h (fun _ => 0) hs0
    have h1 := huniq (fun _ => -1, fun _ => 1)
      ⟨OMA.Helpers.mo359939_exact_neg1, OMA.Helpers.mo359939_harm_const 1, by funext p; simp⟩
    have h2 := huniq (fun _ => 0, fun _ => 0)
      ⟨OMA.Helpers.mo359939_exact_zero, OMA.Helpers.mo359939_harm_const 0, by funext p; simp⟩
    have := congrArg (fun e : OMA.S_mo_359939.Coeff × OMA.S_mo_359939.Coeff => e.2 (0, 0))
      (h1.trans h2.symm)
    simp at this
  · obtain ⟨hh, -, huniq⟩ := h (fun _ => 0) hs0
    have h1 := huniq (fun _ => 1) ⟨OMA.Helpers.mo359939_harm_const 1, by
      have : ((fun _ => 0) - fun _ => 1 : OMA.S_mo_359939.Coeff) = fun _ => -1 := by funext p; simp
      rw [this]; exact OMA.Helpers.mo359939_exact_neg1⟩
    have h2 := huniq (fun _ => 0) ⟨OMA.Helpers.mo359939_harm_const 0, by
      have : ((fun _ => 0) - fun _ => 0 : OMA.S_mo_359939.Coeff) = fun _ => 0 := by funext p; simp
      rw [this]; exact OMA.Helpers.mo359939_exact_zero⟩
    have := congrFun (h1.trans h2.symm) (0, 0)
    simp at this
