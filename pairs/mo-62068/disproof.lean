import OMAStatements.S_mo_62068
import Mathlib

namespace OMA.Helpers.VarEndpointSpace

open OMA.S_mo_62068

/-- The zero function on `[c + 1, c + 2]`. -/
noncomputable def shiftedZero (c : ℝ) : VarFun where
  a := c + 1
  b := c + 2
  hab := by linarith
  f := fun _ => 0
  hf := ⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩

end OMA.Helpers.VarEndpointSpace

open OMA.Helpers.VarEndpointSpace in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62068.main) := by
  rintro ⟨add, hadd, G, _, hG⟩
  letI := G
  set z : OMA.S_mo_62068.VarFun := 0
  set u := shiftedZero z.a
  have h1 : z + u = u := zero_add u
  rw [hG] at h1
  have h2 := (hadd z u).1
  rw [h1] at h2
  have hu : u.a = z.a + 1 := rfl
  rw [hu] at h2
  have : min z.a (z.a + 1) = z.a := min_eq_left (by linarith)
  rw [this] at h2
  linarith
