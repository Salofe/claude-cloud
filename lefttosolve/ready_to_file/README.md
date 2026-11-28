# Ready to file (paused by the usage guard, 28 Nov 15:30 UTC)

Statement + proof pairs that passed the official lint + check.sh in the formalize workflow (range 240-288) but did not
reach its Submit phase (faithfulness review + competitor check) before the guard stopped all workflows.

- oeis-a233252: oeis-a233252.statement.lean (statements/oeis-a233252.lean), oeis-a233252.lean (proofs/)
- oeis-a233163: oeis-a233163.statement.lean (statements/oeis-a233163.lean), oeis-a233163.lean (proofs/)

To file: faithfulness review against the OEIS entry, competitor check (title search for the id), overlap check, then the
usual statement PR + proof PR via the fork Action (CLAUDE.md submission procedure); add the id to
open/own_statement_ids.txt so the watcher re-files the proof when the statement merges.
