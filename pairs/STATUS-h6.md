# Helper h6 status (10 Dec 2026)

- 00:40 UTC: slice 600..747 of lefttosolve/push/candidates_all.json is exhausted: every id in it (in fact all
  but 1 of the 2,597 candidates) already has statements/<id>.lean on upstream main (fresh clone, 10 Dec 00:12 UTC),
  and the site shows them solved. Only 170 OEIS rows of data/extra2.json still lack a statement (mostly research).
- Unproved OEIS statements on main (6,157) are the hard residue; trivial ones already carry rival proof PRs
  (e.g. oeis-a016729: 2 open PRs + reported solved elsewhere; oeis-a188541: proof pending #241806).
- Plan: (1) finish a rival-PR scan of the 1,453 unproved OEIS statements that avoid primes/asymptotics and prove any
  free tractable one (proof-only: pairs/<id>/proof.lean, meta says statement_on_main); (2) else MathOverflow
  questions without a statement (data/extra3.json.gz, ~15k), taking MO ids with id % 6 == 5 to avoid other helpers.
