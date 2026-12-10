import OMAStatements.S_mo_107820

namespace OMA.Helpers

open OMA.S_mo_107820 TensorProduct

theorem mo107820_sub (M : Type) [AddCommGroup M] [Module ℚ M] [Subsingleton M] (N : Type)
    [AddCommGroup N] [Module ℚ N] : Subsingleton (M ⊗[ℚ] N) := by
  refine ⟨fun x y => ?_⟩
  have h : ∀ w : M ⊗[ℚ] N, w = 0 := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b => rw [Subsingleton.elim a 0, zero_tmul]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [h x, h y]

theorem mo107820_sub' (M : Type) [AddCommGroup M] [Module ℚ M] [Subsingleton M] (N : Type)
    [AddCommGroup N] [Module ℚ N] : Subsingleton (N ⊗[ℚ] M) := by
  refine ⟨fun x y => ?_⟩
  have h : ∀ w : N ⊗[ℚ] M, w = 0 := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b => rw [Subsingleton.elim b 0, tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [h x, h y]

end OMA.Helpers

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_107820.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩ h
    simp [OMA.S_mo_107820.fiberDifferential] at h
    simp [h]
  · intro c
    exact ⟨(c, PUnit.unit), by simp [OMA.S_mo_107820.fiberDifferential]⟩
  · rintro ⟨⟨⟩, a⟩ ⟨⟨⟩, b⟩ h
    simp [OMA.S_mo_107820.fiberDifferential] at h
    simp [h]
  · intro c
    exact ⟨(PUnit.unit, -c), by simp [OMA.S_mo_107820.fiberDifferential]⟩
  · intro hs
    have : Subsingleton (ℚ ⊗[ℚ] OMA.S_mo_107820.Z) := OMA.Helpers.mo107820_sub' OMA.S_mo_107820.Z ℚ
    have : Subsingleton (OMA.S_mo_107820.Z ⊗[ℚ] ℚ) := OMA.Helpers.mo107820_sub OMA.S_mo_107820.Z ℚ
    obtain ⟨⟨u, v⟩, huv⟩ := hs ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
    rw [Subsingleton.elim u 0, Subsingleton.elim v 0, Prod.mk_zero_zero, map_zero] at huv
    have := congrArg (TensorProduct.lid ℚ ℚ) huv
    simp at this
  · intro a b _
    exact Subsingleton.elim a b
  · intro c
    exact ⟨0, Subsingleton.elim _ _⟩
  · have : Subsingleton (OMA.S_mo_107820.Z ⊗[ℚ] OMA.S_mo_107820.Z) := OMA.Helpers.mo107820_sub OMA.S_mo_107820.Z OMA.S_mo_107820.Z
    intro a b _
    exact Subsingleton.elim a b
  · have : Subsingleton (OMA.S_mo_107820.Z ⊗[ℚ] OMA.S_mo_107820.Z) := OMA.Helpers.mo107820_sub OMA.S_mo_107820.Z OMA.S_mo_107820.Z
    intro c
    exact ⟨0, Subsingleton.elim _ _⟩
