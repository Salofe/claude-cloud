import OMAStatements.S_mo_463152

open OMA.S_mo_463152

namespace OMA.Helpers

theorem harm463152_partial (φ : ℝ → ℝ) (i : Fin 3) :
    partialD (fun y => φ (y 0)) i = fun x => if i = 0 then deriv φ (x 0) else 0 := by
  funext x
  unfold partialD
  by_cases hi : i = 0
  · subst hi
    simp
  · have : (fun t => φ (Function.update x i t 0)) = fun _ => φ (x 0) := by
      funext t
      rw [Function.update_of_ne (Ne.symm hi)]
    simp [this, hi]

theorem harm463152_partial2 (φ : ℝ → ℝ) (i : Fin 3) :
    partialD (partialD (fun y => φ (y 0)) i) i = fun x => if i = 0 then deriv (deriv φ) (x 0) else 0 := by
  rw [harm463152_partial]
  by_cases hi : i = 0
  · subst hi
    simp only [if_true]
    rw [harm463152_partial]; simp
  · simp only [hi, if_false]
    have := harm463152_partial (fun _ => (0 : ℝ)) i
    simp only [deriv_const', hi, if_false] at this
    exact this

noncomputable def harm463152_phi : Fin 3 → ℝ → ℝ := ![Real.cos, Real.sin, fun _ => 0]

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_463152.main := by
  refine ⟨fun x a => harm463152_phi a (x 0), ?_, ?_, ?_, ?_⟩
  · apply ContDiff.contDiffOn
    rw [contDiff_pi]
    intro a
    fin_cases a <;> simp [harm463152_phi] <;> fun_prop
  · intro x _
    simp [Fin.sum_univ_three, harm463152_phi, Real.cos_sq_add_sin_sq]
  · intro x _ a
    have h1 : ∀ i, partialD (partialD (fun y => harm463152_phi a (y 0)) i) i x =
        if i = 0 then deriv (deriv (harm463152_phi a)) (x 0) else 0 := fun i =>
      congrFun (harm463152_partial2 _ i) x
    have h2 : ∀ i b, partialD (fun y => harm463152_phi b (y 0)) i x =
        if i = 0 then deriv (harm463152_phi b) (x 0) else 0 := fun i b =>
      congrFun (harm463152_partial _ i) x
    simp only [h1, h2, Fin.sum_univ_three]
    simp only [Fin.isValue, if_true, Fin.reduceEq, if_false]
    fin_cases a <;> simp [harm463152_phi, Real.deriv_cos', Real.deriv_sin] <;>
      nlinarith [Real.cos_sq_add_sin_sq (x 0)]
  · refine ⟨![0, 1, 0], ?_, ![Real.pi, 0, 0], ?_, ?_⟩
    · intro h; have := congrFun h 1; simp at this
    · intro h; have := congrFun h 0; simp at this
    · intro h
      have := congrFun h 0
      simp [harm463152_phi] at this
      norm_num at this
