import OMAStatements.S_mo_63272

theorem OMA.solution : type_of% @OMA.S_mo_63272.main := by
  intro C T H _ _ _ _ _ A dF wedgeF hA hd
  have key : ∀ B, dF B = wedgeF (B -ᵥ A) := by
    intro B
    have := hd A (B -ᵥ A)
    rw [vsub_vadd, hA, zero_add] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext B
    simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker]
    constructor
    · intro hB
      exact ⟨B -ᵥ A, by rw [← key]; exact hB, vsub_vadd B A⟩
    · rintro ⟨a, ha, rfl⟩
      rw [key, vadd_vsub]
      exact ha
  · intro h0
    ext B
    simp [key, h0]
  · intro a ha hne
    refine ⟨fun s t hst => ?_, fun t => ?_⟩
    · have h1 : s • a = t • a := vadd_right_cancel A hst
      exact smul_left_injective ℝ hne h1
    · rw [key, vadd_vsub, map_smul, LinearMap.mem_ker.mp ha, smul_zero]
  · intro L V _ a x y z
    simp [OMA.S_mo_63272.cyc]
