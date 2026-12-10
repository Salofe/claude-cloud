import OMAStatements.S_mo_408947
import Mathlib

/-! Counterexample on `Bool`: every vertical relation holds (so every class and lifting condition is
trivial and `K` is unconstrained), the horizontal preorder is `≤`, and `K x y = !x`. With
`a = b = false` and `c = d = true` the hypotheses hold but `K a b = true` is not `≤ K c d = false`. -/

open OMA.S_mo_408947

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408947.main) := by
  intro h
  have hV : CatRel (fun _ _ : Bool => True) := ⟨fun _ => trivial, fun _ _ _ _ _ => trivial⟩
  have hH : CatRel (fun x y : Bool => x ≤ y) :=
    ⟨fun a => le_refl a, fun _ _ _ h1 h2 => le_trans h1 h2⟩
  have hF : FunOFS (fun _ _ : Bool => True) (fun _ _ => True) (fun _ _ => True)
      (fun x _ => !x) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _ _; simp [Orth]
    · intro _ _ _; simp [Orth]
    · intro _ _ _; simp
    · intro _ _ _ _ _ _ _ _; trivial
  have := h Bool (fun _ _ => True) (fun x y => x ≤ y) (fun _ _ => True) (fun _ _ => True)
    (fun x _ => !x) hV hH hF false false true true trivial trivial (by decide) (by decide)
  exact absurd this (by decide)
