import OMAStatements.S_mo_203931
import Mathlib

/-!
Proof idea. Part one is the defining equation of the fibre product. For part two, the pair
`w.1` already satisfies `f x = t = y u`, so it is the unique element of `X x_Y U` over `w.1`.
-/

namespace OMA.Helpers

theorem mo203931_main : type_of% @OMA.S_mo_203931.main := by
  intro X Y Z U f g y
  refine ⟨fun p => ?_, fun w t ht => ?_⟩
  · rw [p.2]
  · simp only [Prod.mk.injEq] at ht
    obtain ⟨h1, h2⟩ := ht
    refine ⟨⟨w.1, by rw [h1, h2]⟩, ⟨rfl, h2⟩, ?_⟩
    rintro q ⟨hq, -⟩
    exact Subtype.ext hq

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_203931.main := OMA.Helpers.mo203931_main
