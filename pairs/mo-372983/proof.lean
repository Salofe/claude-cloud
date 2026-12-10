import OMAStatements.S_mo_372983
import Mathlib


namespace OMA.Helpers.Mo372983
open OMA.S_mo_372983

/-- Lower with colour 0, lower with colour 1, raise with colour 0. -/
def w0 : List Letter := [(0, false), (1, false), (0, true)]

theorem crystal_none : crystalWord w0 = none := by decide +kernel

theorem lie_entry : lieWord w0 0 1 = -1 := by
  simp [lieWord, w0, lieStep, unitMat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.sub_apply]

theorem lie_ne : lieWord w0 ≠ 0 := by
  intro h
  have := lie_entry
  rw [h] at this
  norm_num at this

end OMA.Helpers.Mo372983

open OMA.Helpers.Mo372983 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372983.main) := by
  intro h
  exact lie_ne (h w0 crystal_none)
