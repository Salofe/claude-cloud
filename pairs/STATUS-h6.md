# Helper h6 status (10 Dec 2026)

- 00:40 UTC: slice 600..747 of lefttosolve/push/candidates_all.json is exhausted: every id in it (in fact all
  but 1 of the 2,597 candidates) already has statements/<id>.lean on upstream main (fresh clone, 10 Dec 00:12 UTC),
  and the site shows them solved. Only 170 OEIS rows of data/extra2.json still lack a statement (mostly research).
- Unproved OEIS statements on main (6,157) are the hard residue; trivial ones already carry rival proof PRs
  (e.g. oeis-a016729: 2 open PRs + reported solved elsewhere; oeis-a188541: proof pending #241806).
- Plan: (1) finish a rival-PR scan of the 1,453 unproved OEIS statements that avoid primes/asymptotics and prove any
  free tractable one (proof-only: pairs/<id>/proof.lean, meta says statement_on_main); (2) else MathOverflow
  questions without a statement (data/extra3.json.gz, ~15k), taking MO ids with id % 6 == 5 to avoid other helpers.

## Progress (01:30 UTC)
- pairs/oeis-a121255: proof only (statement on main since 29 Nov). Accepted locally. Three older rival proof PRs
  (#140331, #164686, #195174) are valid under our checker but have sat with state "sent" and no verdict for 5-10 days;
  the desk does not list them as pending. File as a single-file PR (title oeis-a121255); it may still lose to them.
- pairs/oeis-a121254: statement + proof (batch pair). Model copied with attribution from the merged a121255 statement.
  Rival statement-only PR #192301 (camellia2026) defines a by the conjectured g.f. (circular).
- Triage notes: nearly every easy unproved statement is pending, flagged (content/open_review.json) or reported
  solved elsewhere; desk/next?problem=<id> is the reliable filter (proof_pending / statement_under_review).
- MO 314229 (oblong tilings) attempt recorded in lefttosolve/moonshots/mo-314229-oblongs/.
