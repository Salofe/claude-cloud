import OMAStatements.S_oeis_a324249

/-!
Proof for the A324249 statement: every claim is a finite computation with the reduced Collatz map,
checked by the kernel. The non-periodicity witness is `27` and `283 = 27 + 256`, whose dropping
times are `37` and `15`.
-/

namespace OMA.Helpers

open OMA.S_oeis_a324249

theorem a324249_prefix :
    ((List.range 399).map (fun j => 2 * j + 3)).filter
      (fun n => (List.range 6).all (fun k => n ≤ trajectory n k)) = starts := by
  decide +kernel

theorem a324249_drops : ∀ i : Fin 59, 5 < times[i.val]! ∧ DropsAt starts[i.val]! times[i.val]! := by
  unfold DropsAt
  decide +kernel

theorem a324249_d27 : DropsAt 27 37 := by
  unfold DropsAt
  decide +kernel

theorem a324249_d283 : DropsAt 283 15 := by
  unfold DropsAt
  decide +kernel

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a324249.main :=
  ⟨OMA.Helpers.a324249_prefix, by decide +kernel, by decide +kernel, OMA.Helpers.a324249_drops,
    ⟨27, 283, 37, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      OMA.Helpers.a324249_d27, OMA.Helpers.a324249_d283, by norm_num⟩⟩
