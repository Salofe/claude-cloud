import OMAStatements.S_mo_297890

namespace OMA.Helpers

theorem mo297890_lt (c ε b : ℝ) (h : c < b ^ 2 ∨ 1 + ε < |b|) :
    (c : WithTop ℝ) < OMA.S_mo_297890.cost ε b := by
  unfold OMA.S_mo_297890.cost OMA.S_mo_297890.path
  split_ifs with hb
  · rw [WithTop.coe_lt_coe]
    rcases h with h | h
    · exact h
    · rw [mul_one] at hb
      linarith
  · exact WithTop.coe_lt_top c

end OMA.Helpers

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_297890.main := by
  refine ⟨fun a t => ?_, ?_⟩
  · have h := (hasDerivAt_id t).const_mul a
    rw [mul_one] at h
    exact h
  intro e he hlim a
  have hcont : Tendsto (fun n => |a| - e n) atTop (𝓝 (|a| - 0)) :=
    tendsto_const_nhds.sub hlim
  rw [sub_zero] at hcont
  refine ⟨fun u hu c hc => ?_, ⟨fun _ => a, tendsto_const_nhds, ?_⟩⟩
  · by_cases ha : |a| ≤ 1
    · have hc' : c < a ^ 2 := by
        unfold OMA.S_mo_297890.cost OMA.S_mo_297890.path at hc
        rw [mul_one, add_zero, if_pos ha, WithTop.coe_lt_coe] at hc
        exact hc
      have hsq : Tendsto (fun n => u n ^ 2) atTop (𝓝 (a ^ 2)) := hu.pow 2
      filter_upwards [hsq.eventually (lt_mem_nhds hc')] with n hn
      exact OMA.Helpers.mo297890_lt c (e n) (u n) (Or.inl hn)
    · push Not at ha
      have hd : Tendsto (fun n => |u n| - e n) atTop (𝓝 (|a| - 0)) :=
        (hu.abs).sub hlim
      rw [sub_zero] at hd
      filter_upwards [hd.eventually (lt_mem_nhds ha)] with n hn
      exact OMA.Helpers.mo297890_lt c (e n) (u n) (Or.inr (by linarith))
  · by_cases ha : |a| ≤ 1
    · refine Eventually.of_forall (fun n => ?_)
      unfold OMA.S_mo_297890.cost OMA.S_mo_297890.path
      rw [mul_one, add_zero, if_pos ha, if_pos (by linarith [he n])]
    · push Not at ha
      filter_upwards [hcont.eventually (lt_mem_nhds ha)] with n hn
      unfold OMA.S_mo_297890.cost OMA.S_mo_297890.path
      rw [mul_one, add_zero, if_neg (by linarith), if_neg (by linarith)]
