import OMAStatements.S_oeis_a147638
import Mathlib

/-! The seventh listed triple is (1701, 1701, 1048576), and 1701 + 1701 is not 1048576,
so the triple is not admissible and the record claim fails at index 6. -/

namespace OMA.Helpers.A147638
open OMA.S_oeis_a147638

theorem seventh_not_valid : ¬ valid 1701 1701 1048576 := by
  rintro ⟨-, h, -, -⟩
  norm_num at h

end OMA.Helpers.A147638

open OMA.Helpers.A147638 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a147638.main) := by
  intro h
  exact seventh_not_valid (h ⟨6, by norm_num⟩).1
