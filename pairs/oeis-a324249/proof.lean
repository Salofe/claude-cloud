import OMAStatements.S_oeis_a324249
import Mathlib

/-! Proof of the A324249 finite verification: every part is a kernel computation. -/

namespace OMA.Helpers.A324249
open OMA.S_oeis_a324249

instance dropsDec (n k : ℕ) : Decidable (DropsAt n k) := by
  unfold DropsAt; infer_instance

theorem part1 :
    ((List.range 399).map (fun j => 2 * j + 3)).filter
      (fun n => (List.range 6).all (fun k => n ≤ trajectory n k)) = starts := by
  decide +kernel

theorem part3 : ∀ i : Fin 59, 5 < times[i.val]! ∧ DropsAt starts[i.val]! times[i.val]! := by
  decide +kernel

theorem part4 : DropsAt 27 37 ∧ DropsAt 283 15 := by decide +kernel

end OMA.Helpers.A324249

open OMA.Helpers.A324249 in
theorem OMA.solution : type_of% @OMA.S_oeis_a324249.main :=
  ⟨part1, by decide, by decide, part3, ⟨27, 283, 37, 15, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, part4.1, part4.2, by norm_num⟩⟩
