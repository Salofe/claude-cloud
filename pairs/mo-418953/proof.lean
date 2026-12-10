import OMAStatements.S_mo_418953
import Mathlib

/-!
Proof idea: take radius `r = 2` (the 5 x 5 x 5 cube) and squared distance `d = 2`. A computer
search (bipartite matching) gives a permutation `σ` of the 125 lattice points with
`squaredDistance p (σ p) = 2` for every `p`; it is written below as a lookup table on the
flattened index `25 x + 5 y + z` together with its inverse, and all properties are checked by
`decide`. The permutation matrix of `σ` is unitary and vanishes off the distance-2 pairs.
-/

namespace OMA.Helpers

open OMA.S_mo_418953

def cube418953Enc (p : Cube 2) : Fin 125 :=
  ⟨25 * p.1.val + 5 * p.2.1.val + p.2.2.val, by omega⟩

def cube418953Dec (k : Fin 125) : Cube 2 :=
  (⟨k.val / 25, by omega⟩, ⟨k.val / 5 % 5, by omega⟩, ⟨k.val % 5, by omega⟩)

def cube418953T : Fin 125 → Fin 125 :=
  ![30, 25, 6, 27, 28, 1, 2, 3, 38, 13, 40, 5, 16, 19, 8, 35, 20, 11, 24, 23, 46, 47, 42, 49, 48, 55, 50, 33, 4, 9, 0, 51, 26, 7, 14, 15, 66, 17, 34, 69, 10, 21, 12, 67, 18, 41, 22, 71, 68, 73, 76, 57, 78, 29, 84, 75, 60, 63, 62, 39, 36, 31, 32, 43, 58, 61, 70, 37, 72, 89, 96, 45, 98, 99, 44, 105, 102, 81, 54, 103, 100, 101, 52, 53, 64, 115, 56, 83, 82, 59, 110, 65, 122, 113, 74, 121, 120, 117, 124, 119, 80, 107, 106, 109, 108, 111, 112, 77, 104, 79, 116, 85, 86, 87, 88, 91, 92, 97, 114, 123, 90, 95, 118, 93, 94]

def cube418953Ti : Fin 125 → Fin 125 :=
  ![30, 5, 6, 7, 28, 11, 2, 33, 14, 29, 40, 17, 42, 9, 34, 35, 12, 37, 44, 13, 16, 41, 46, 19, 18, 1, 32, 3, 4, 53, 0, 61, 62, 27, 38, 15, 60, 67, 8, 59, 10, 45, 22, 63, 74, 71, 20, 21, 24, 23, 26, 31, 82, 83, 78, 25, 86, 51, 64, 89, 56, 65, 58, 57, 84, 91, 36, 43, 48, 39, 66, 47, 68, 49, 94, 55, 50, 107, 52, 109, 100, 77, 88, 87, 54, 111, 112, 113, 114, 69, 120, 115, 116, 123, 124, 121, 70, 117, 72, 73, 80, 81, 76, 79, 108, 75, 102, 101, 104, 103, 90, 105, 106, 93, 118, 85, 110, 97, 122, 99, 96, 95, 92, 119, 98]

def cube418953Perm : Equiv.Perm (Cube 2) where
  toFun p := cube418953Dec (cube418953T (cube418953Enc p))
  invFun p := cube418953Dec (cube418953Ti (cube418953Enc p))
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem cube418953_dist : ∀ p : Cube 2, squaredDistance p (cube418953Perm p) = 2 := by
  decide +kernel

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_418953.main := by
  refine ⟨2, 2, by norm_num, by norm_num, (cube418953Perm.toPEquiv.toMatrix : Matrix _ _ ℂ), ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    have hstar : star (cube418953Perm.toPEquiv.toMatrix : Matrix _ _ ℂ) =
        cube418953Perm.symm.toPEquiv.toMatrix := by
      ext i j
      simp only [Matrix.star_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
        Option.mem_def, Option.some.injEq]
      by_cases h : cube418953Perm j = i
      · have h' : cube418953Perm.symm i = j := by rw [← h]; simp
        simp [h, h']
      · have h' : cube418953Perm.symm i ≠ j := by
          intro h''; apply h; rw [← h'']; simp
        simp [h, h']
    rw [hstar, ← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm,
      Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]
  · intro i j hij
    rw [PEquiv.toMatrix_apply]
    have hne : cube418953Perm i ≠ j := by
      intro h; apply hij; rw [← h, cube418953_dist]; norm_num
    simp [hne]
