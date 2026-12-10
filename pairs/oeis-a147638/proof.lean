import OMAStatements.S_oeis_a147638

/-!
Disproof of the A147638 statement as written: its seventh triple is `(1701, 1701, 1048576)`,
which is not `valid` (`1701 + 1701 ≠ 1048576`, and `1701 < 1701` fails), so `IsRecord` fails at
index `6`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a147638.main) := by
  intro h
  have h6 := (h ⟨6, by norm_num⟩).1
  simp [OMA.S_oeis_a147638.valid, OMA.S_oeis_a147638.aValues, OMA.S_oeis_a147638.bValues,
    OMA.S_oeis_a147638.cValues] at h6
