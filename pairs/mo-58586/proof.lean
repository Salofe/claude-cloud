import OMAStatements.S_mo_58586

namespace OMA.Helpers

open Matrix OMA.S_mo_58586

theorem mo58586_res {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ)
    (hM : ∀ i j, j ∉ neighbors i → M i j = 0) (S : Finset (Fin n)) (z : Fin n → ℝ)
    (hz : ∀ j, j ∉ S → z j = 0) (i : Fin n) :
    rowResidual M q S (fun j => z j) i = (M *ᵥ z) i + q i := by
  unfold rowResidual
  rw [add_comm (q i)]
  congr 1
  have h1 : ∀ j : Fin n, (if j ∈ neighbors i then M i j * z j else 0) = M i j * z j := by
    intro j
    split_ifs with h
    · rfl
    · rw [hM i j h, zero_mul]
  rw [Finset.sum_coe_sort S (fun j => if j ∈ neighbors i then M i j * z j else 0)]
  simp only [h1]
  rw [mulVec, dotProduct]
  apply Finset.sum_subset (Finset.subset_univ S)
  intro j _ hj
  rw [hz j hj, mul_zero]

end OMA.Helpers

open Matrix OMA.S_mo_58586 in
theorem OMA.solution : type_of% @OMA.S_mo_58586.main := by
  intro n M q hM
  constructor
  · rintro ⟨z, hz0, hw0, hdot⟩
    classical
    let S : Finset (Fin n) := Finset.univ.filter (fun i => 0 < z i)
    have hzS : ∀ j, j ∉ S → z j = 0 := by
      intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      exact le_antisymm hj (hz0 j)
    refine ⟨S, fun j => z j, fun j => hz0 j, fun i hi => ?_, fun i _ => ?_⟩
    · rw [OMA.Helpers.mo58586_res M q hM S z hzS]
      have hterm : ∀ k ∈ Finset.univ, 0 ≤ z k * ((M *ᵥ z) k + q k) :=
        fun k _ => mul_nonneg (hz0 k) (hw0 k)
      have := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hdot i (Finset.mem_univ i)
      have hzi : 0 < z i := by simpa [S] using hi
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    · rw [OMA.Helpers.mo58586_res M q hM S z hzS]
      exact hw0 i
  · rintro ⟨S, x, hx0, hS, hnS⟩
    classical
    let z : Fin n → ℝ := fun j => if h : j ∈ S then x ⟨j, h⟩ else 0
    have hzS : ∀ j, j ∉ S → z j = 0 := fun j hj => by simp [z, hj]
    have hxz : (fun j : S => z j) = x := by
      funext j
      simp [z, j.2]
    have hres : ∀ i, (M *ᵥ z) i + q i = rowResidual M q S x i := by
      intro i
      rw [← OMA.Helpers.mo58586_res M q hM S z hzS i, hxz]
    refine ⟨z, fun j => ?_, fun i => ?_, ?_⟩
    · simp only [z]
      split_ifs
      · exact hx0 _
      · exact le_rfl
    · rw [hres]
      by_cases hi : i ∈ S
      · rw [hS i hi]
      · exact hnS i hi
    · apply Finset.sum_eq_zero
      intro i _
      show z i * ((M *ᵥ z) i + q i) = 0
      rw [hres]
      by_cases hi : i ∈ S
      · rw [hS i hi, mul_zero]
      · rw [hzS i hi, zero_mul]
