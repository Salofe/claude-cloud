import OMAStatements.S_mo_223803
import Mathlib

/-! A finite verification for each of the four primes: expand the Mirimanoff polynomials as explicit sums of
monomials, normalize the difference of the two sides with `ring_nf`, and reduce the coefficients modulo `p`
(`reduce_mod_char`), which leaves `0`. -/

namespace OMA.Helpers

open Polynomial OMA.S_mo_223803

theorem mir223803_5 : MirRel 5 := by
  unfold MirRel mir
  rw [show Finset.Icc 1 (5 - 1) = {1, 2, 3, 4} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    map_pow, map_natCast, show 2 - 1 = 1 from rfl, show 3 - 1 = 2 from rfl, show 4 - 1 = 3 from rfl, show 5 - 1 = 4 from rfl, show 5 - 2 = 3 from rfl]
  norm_num
  rw [← sub_eq_zero]
  ring_nf
  reduce_mod_char

theorem mir223803_7 : MirRel 7 := by
  unfold MirRel mir
  rw [show Finset.Icc 1 (7 - 1) = {1, 2, 3, 4, 5, 6} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    map_pow, map_natCast, show 2 - 1 = 1 from rfl, show 3 - 1 = 2 from rfl, show 4 - 1 = 3 from rfl, show 5 - 1 = 4 from rfl, show 6 - 1 = 5 from rfl, show 7 - 1 = 6 from rfl, show 7 - 2 = 5 from rfl]
  norm_num
  rw [← sub_eq_zero]
  ring_nf
  reduce_mod_char

theorem mir223803_11 : MirRel 11 := by
  unfold MirRel mir
  rw [show Finset.Icc 1 (11 - 1) = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    map_pow, map_natCast, show 2 - 1 = 1 from rfl, show 3 - 1 = 2 from rfl, show 4 - 1 = 3 from rfl, show 5 - 1 = 4 from rfl, show 6 - 1 = 5 from rfl, show 7 - 1 = 6 from rfl, show 8 - 1 = 7 from rfl, show 9 - 1 = 8 from rfl, show 10 - 1 = 9 from rfl, show 11 - 1 = 10 from rfl, show 11 - 2 = 9 from rfl]
  norm_num
  rw [← sub_eq_zero]
  ring_nf
  reduce_mod_char

theorem mir223803_13 : MirRel 13 := by
  unfold MirRel mir
  rw [show Finset.Icc 1 (13 - 1) = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    map_pow, map_natCast, show 2 - 1 = 1 from rfl, show 3 - 1 = 2 from rfl, show 4 - 1 = 3 from rfl, show 5 - 1 = 4 from rfl, show 6 - 1 = 5 from rfl, show 7 - 1 = 6 from rfl, show 8 - 1 = 7 from rfl, show 9 - 1 = 8 from rfl, show 10 - 1 = 9 from rfl, show 11 - 1 = 10 from rfl, show 12 - 1 = 11 from rfl, show 13 - 1 = 12 from rfl, show 13 - 2 = 11 from rfl]
  norm_num
  rw [← sub_eq_zero]
  ring_nf
  reduce_mod_char

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_223803.main := by
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact OMA.Helpers.mir223803_5
  · exact OMA.Helpers.mir223803_7
  · exact OMA.Helpers.mir223803_11
  · exact OMA.Helpers.mir223803_13
