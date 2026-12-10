import OMAStatements.S_mo_408947
import Mathlib

open OMA.S_mo_408947 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408947.main) := by
  intro h
  have hV : CatRel (fun _ _ : Fin 2 => True) := ⟨fun _ => trivial, fun _ _ _ _ _ => trivial⟩
  have hH : CatRel (fun a b : Fin 2 => b ≤ a) :=
    ⟨fun a => le_refl a, fun _ _ _ hab hbc => le_trans hbc hab⟩
  have hF : FunOFS (fun _ _ : Fin 2 => True) (fun _ _ => True) (fun _ _ => True)
      (fun a b : Fin 2 => if a = 1 ∧ b = 0 then 1 else 0) := by
    refine ⟨fun a b _ => ?_, fun c d _ => ?_, fun a b _ => ⟨trivial, trivial, trivial, trivial⟩,
      fun _ _ _ _ _ _ _ _ => trivial⟩
    · exact ⟨fun _ _ _ _ _ _ _ => trivial, fun _ => trivial⟩
    · exact ⟨fun _ _ _ _ _ _ _ => trivial, fun _ => trivial⟩
  have := h (Fin 2) (fun _ _ => True) (fun a b => b ≤ a) (fun _ _ => True) (fun _ _ => True)
    (fun a b => if a = 1 ∧ b = 0 then 1 else 0) hV hH hF 1 1 1 0 trivial trivial le_rfl
    (by decide)
  revert this
  decide
