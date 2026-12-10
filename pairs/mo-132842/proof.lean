import OMAStatements.S_mo_132842
import Mathlib

namespace OMA.Helpers

theorem m132_spec (n : ℕ) (hn : 0 < n) (c : ℂ) :
    spectrum ℂ (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) c) = {c} := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact spectrum.scalar_eq c

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_132842.main := by
  intro n hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) = algebraMap ℂ _ 1 := (map_one _).symm
  have h2 : (-1 : Matrix (Fin n) (Fin n) ℂ) = algebraMap ℂ _ (-1) := by
    rw [map_neg, map_one]
  refine ⟨1, 1, -1, one_mem _, ⟨one_mem _, fun j => ⟨1, by simp⟩⟩,
    ⟨by rw [Matrix.mem_unitaryGroup_iff]; simp, fun j => ⟨1, by simp⟩⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
    simp at this
    norm_num at this
  · rw [h1, m132_spec n hn]
  · rw [h2, m132_spec n hn]
  · rw [h2, h1, m132_spec n hn, m132_spec n hn]
    intro h
    have := Set.singleton_eq_singleton_iff.mp h
    norm_num at this
