import OMAStatements.S_mo_60979

namespace OMA.Helpers
open OMA.S_mo_60979

theorem ell60979_j {K : Type*} [Field K] (W V : Model K) (C : WeierstrassCurve.VariableChange K)
    (h : C • W.val = V.val) : jValue W = jValue V := by
  obtain ⟨W, hW⟩ := W
  obtain ⟨V, hV⟩ := V
  simp only at h
  subst h
  unfold jValue
  simp only
  exact (WeierstrassCurve.variableChange_j W C).symm

theorem ell60979_univ {K : Type*} [Field K] (f : Model K → K) :
    (∀ (W V : Model K) (C : WeierstrassCurve.VariableChange K),
      C • W.val = V.val → f W = f V) ↔
    ∃! g : Classes K → K, ∀ W, g (classOf W) = f W := by
  constructor
  · intro hf
    refine ⟨Quotient.lift f (fun W V hWV => by obtain ⟨C, h⟩ := hWV; exact hf W V C h),
      fun W => rfl, fun g hg => ?_⟩
    funext x
    induction x using Quotient.ind with
    | _ W => exact hg W
  · rintro ⟨g, hg, _⟩ W V C h
    rw [← hg W, ← hg V]
    congr 1
    exact Quotient.sound ⟨C, h⟩

end OMA.Helpers

open OMA.S_mo_60979 OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_60979.main := by
  intro K _
  exact ⟨ell60979_univ, (ell60979_univ jValue).mp ell60979_j⟩
