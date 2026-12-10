import OMAStatements.S_mo_106922
import Mathlib

open OMA.S_mo_106922 in
theorem OMA.solution : type_of% @OMA.S_mo_106922.main := by
  refine ⟨fun _ => 1, contDiff_const, ?_, ?_⟩
  · intro U _ a b s _ _ _ x _
    simp only [connection]
    ring
  · rintro p ⟨U, _, hpU, s, _, hs, hpar⟩
    have h := hpar (fun _ => 1) contDiffOn_const p hpU
    simp only [connection, one_mul] at h
    exact hs p hpU h
