import OMAStatements.S_mo_203989
import Mathlib

/-!
Disproof of the statement for MathOverflow 203989 (first Chern class versus the compactifying
divisor of Ramanujam's surface).

Counterexample: the class `A = C₁`, the total transform of the first exceptional curve over the
cusp (the third basis vector in the order `H, E, C₁, C₂, C₃, T₁, ..., T₅`). Its pairing with the
boundary class is `-(1 * (-1)) = 1 > 0`, and its pairing with the Poincaré dual of the first Chern
class is also `-(1 * (-1)) = 1`, so the strict inequality `A · D' > c₁[A]` fails. Both pairings
are finite integer computations, checked by `decide`.
-/

namespace OMA.Helpers

/-- The class `C₁`. -/
def classC1_203989 : OMA.S_mo_203989.HomologyClass := ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0]

theorem pos_203989 :
    0 < OMA.S_mo_203989.intersection classC1_203989 OMA.S_mo_203989.boundaryClass := by
  decide

theorem not_gt_203989 :
    ¬ (OMA.S_mo_203989.intersection classC1_203989 OMA.S_mo_203989.boundaryClass >
      OMA.S_mo_203989.intersection classC1_203989 OMA.S_mo_203989.firstChernDual) := by
  decide

end OMA.Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_203989.main) := fun h =>
  OMA.Helpers.not_gt_203989 (h _ OMA.Helpers.pos_203989)
