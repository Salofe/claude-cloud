import OMAReductions.R_oeis_a268913_R1
import Mathlib

/-! For each odd `n` with `111 < n ≤ 195`, an explicit `3 × 3` array of nine distinct primes with all
row and column sums `n`; every property is decided by evaluation. -/

theorem OMA.solution : OMA.R_oeis_a268913_R1.H1 := by
  intro n hodd h1 h2
  obtain ⟨t, rfl⟩ := hodd
  have ht1 : 56 ≤ t := by omega
  have ht2 : t ≤ 97 := by omega
  interval_cases t
  · exact ⟨![![67, 5, 41], ![17, 37, 59], ![29, 71, 13]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![31, 37, 47], ![43, 11, 61], ![41, 67, 7]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![29, 47, 41], ![5, 59, 53], ![83, 11, 23]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![59, 17, 43], ![41, 5, 73], ![19, 97, 3]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![13, 79, 29], ![67, 23, 31], ![41, 19, 61]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![11, 41, 71], ![23, 53, 47], ![89, 29, 5]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![79, 41, 5], ![29, 13, 83], ![17, 71, 37]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![31, 43, 53], ![67, 47, 13], ![29, 37, 61]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![89, 23, 17], ![11, 47, 71], ![29, 59, 41]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![61, 3, 67], ![23, 97, 11], ![47, 31, 53]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![13, 41, 79], ![17, 73, 43], ![103, 19, 11]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![89, 17, 29], ![5, 107, 23], ![41, 11, 83]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![47, 37, 53], ![61, 59, 17], ![29, 41, 67]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![37, 29, 73], ![71, 7, 61], ![31, 103, 5]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![17, 71, 53], ![11, 47, 83], ![113, 23, 5]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![23, 37, 83], ![31, 59, 53], ![89, 47, 7]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![5, 109, 31], ![79, 23, 43], ![61, 13, 71]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![61, 19, 67], ![79, 31, 37], ![7, 97, 43]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![53, 79, 17], ![37, 3, 109], ![59, 67, 23]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![19, 79, 53], ![23, 61, 67], ![109, 11, 31]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![29, 41, 83], ![11, 89, 53], ![113, 23, 17]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![101, 31, 23], ![43, 107, 5], ![11, 17, 127]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![109, 11, 37], ![41, 103, 13], ![7, 43, 107]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![47, 41, 71], ![23, 107, 29], ![89, 11, 59]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![11, 43, 107], ![109, 5, 47], ![41, 113, 7]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![59, 7, 97], ![61, 73, 29], ![43, 83, 37]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![23, 41, 101], ![137, 17, 11], ![5, 107, 53]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![47, 83, 37], ![31, 23, 113], ![89, 61, 17]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![37, 79, 53], ![59, 7, 103], ![73, 83, 13]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![59, 11, 101], ![41, 107, 23], ![71, 53, 47]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![19, 83, 71], ![17, 67, 89], ![137, 23, 13]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![67, 7, 101], ![103, 41, 31], ![5, 127, 43]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![89, 83, 5], ![41, 23, 113], ![47, 71, 59]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![73, 47, 59], ![101, 61, 17], ![5, 71, 103]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![43, 11, 127], ![71, 73, 37], ![67, 97, 17]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![73, 43, 67], ![97, 79, 7], ![13, 61, 109]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![53, 29, 103], ![43, 139, 3], ![89, 17, 79]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![71, 7, 109], ![13, 107, 67], ![103, 73, 11]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![139, 37, 13], ![43, 79, 67], ![7, 73, 109]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![37, 71, 83], ![23, 101, 67], ![131, 19, 41]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![73, 61, 59], ![7, 89, 97], ![113, 43, 37]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
  · exact ⟨![![23, 41, 131], ![83, 53, 59], ![89, 101, 5]], by unfold OMA.S_oeis_a268913.IsPrimeSemimagic; decide⟩
