import OMAStatements.S_mo_219929
import Mathlib


namespace OMA.Helpers.Mo219929
open OMA.S_mo_219929

variable {R : Type} {T : Set (Formula R)}

theorem imp_self' (G : Set (Formula R)) (p : Formula R) : Derives T G (.imp p p) :=
  Derives.mp (Derives.mp (Derives.s p (.imp p p) p) (Derives.k p (.imp p p))) (Derives.k p p)

theorem weaken_imp {G : Set (Formula R)} {p q : Formula R} (h : Derives T G q) :
    Derives T G (.imp p q) :=
  Derives.mp (Derives.k q p) h

theorem deduction {G : Set (Formula R)} {p q : Formula R}
    (h : Derives T (insert p G) q) : Derives T G (.imp p q) := by
  induction h with
  | hyp hq =>
    rcases Set.mem_insert_iff.mp hq with rfl | hq
    · exact imp_self' G _
    · exact weaken_imp (Derives.hyp hq)
  | ax hq => exact weaken_imp (Derives.ax hq)
  | k a b => exact weaken_imp (Derives.k a b)
  | s a b c => exact weaken_imp (Derives.s a b c)
  | classicalCases a b => exact weaken_imp (Derives.classicalCases a b)
  | allImp x a b hx => exact weaken_imp (Derives.allImp x a b hx)
  | exImp x a b hx => exact weaken_imp (Derives.exImp x a b hx)
  | mp _ _ ih1 ih2 =>
    exact Derives.mp (Derives.mp (Derives.s _ _ _) ih1) ih2
  | @gen x r hfresh _ ih =>
    have hp : x ∉ p.fv := hfresh p (Set.mem_insert _ _)
    have hG : Fresh x G := fun s hs => hfresh s (Set.mem_insert_of_mem _ hs)
    exact Derives.mp (Derives.allImp x p r hp) (Derives.gen hG ih)

end OMA.Helpers.Mo219929

open OMA.Helpers.Mo219929 in
open OMA.S_mo_219929 in
theorem OMA.solution : type_of% @OMA.S_mo_219929.main := by
  intro R T G p q
  refine ⟨fun h1 h2 => ?_, fun x hx hq hex hpq => ?_⟩
  · exact Derives.mp (Derives.mp (Derives.classicalCases p q) (deduction h1)) (deduction h2)
  · exact Derives.mp (Derives.mp (Derives.exImp x p q hq) (Derives.gen hx (deduction hpq))) hex
