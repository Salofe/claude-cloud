import OMAStatements.S_mo_408947
import Mathlib

/-! Counterexample on the chain `Fin 3` (objects 0 < 1 < 2), vertical preorder `≤`.
The factorisation system is the one given by reflecting onto the full subcategory on 1 and 2:
the left class is the identities plus `0 ≤ 1`, the right class is the identities plus `1 ≤ 2`,
and the chosen middle object is `K a b = max a (min b 1)`; both classes are exactly the
orthogonal complements of each other and `K` is monotone. The horizontal preorder is the
identities plus `0 → 2`. For the frame `a = 0`, `b = c = d = 2` all hypotheses hold, but
`K 0 2 = 1` and `K 2 2 = 2`, and there is no horizontal arrow from 1 to 2. -/

open OMA.S_mo_408947

namespace OMA.Helpers

/-- The middle object of the factorisation of `a ≤ b`: reflection through 1. -/
def mo408947Mid (a b : Fin 3) : Fin 3 := max a (min b 1)

/-- Left class: identities and `0 ≤ 1`. -/
def mo408947Left (a b : Fin 3) : Prop := a ≤ b ∧ b ≤ max a 1

/-- Right class: identities and `1 ≤ 2`. -/
def mo408947Right (a b : Fin 3) : Prop := a ≤ b ∧ mo408947Mid a b = a

/-- Horizontal preorder: identities and one arrow from 0 to 2. -/
def mo408947Horiz (a b : Fin 3) : Prop := a = b ∨ (a = 0 ∧ b = 2)

theorem mo408947_vert : CatRel (fun x y : Fin 3 => x ≤ y) := by
  unfold CatRel; dsimp only; decide

theorem mo408947_horiz : CatRel mo408947Horiz := by
  unfold CatRel mo408947Horiz; decide

theorem mo408947_ofs :
    FunOFS (fun x y : Fin 3 => x ≤ y) mo408947Left mo408947Right mo408947Mid := by
  unfold FunOFS Orth mo408947Left mo408947Right mo408947Mid
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem mo408947_fail : ¬ mo408947Horiz (mo408947Mid 0 2) (mo408947Mid 2 2) := by
  unfold mo408947Horiz mo408947Mid; decide

end OMA.Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408947.main) := by
  intro h
  exact OMA.Helpers.mo408947_fail
    (h (Fin 3) (fun x y => x ≤ y) OMA.Helpers.mo408947Horiz OMA.Helpers.mo408947Left
      OMA.Helpers.mo408947Right OMA.Helpers.mo408947Mid OMA.Helpers.mo408947_vert
      OMA.Helpers.mo408947_horiz OMA.Helpers.mo408947_ofs 0 2 2 2 (by decide) (by decide)
      (by unfold OMA.Helpers.mo408947Horiz; decide) (by unfold OMA.Helpers.mo408947Horiz; decide))
