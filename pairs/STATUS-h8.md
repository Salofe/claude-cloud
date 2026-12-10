# Helper h8 status (10 Dec 2026, ~01:05 UTC)

- Slice 1520..1667 of lefttosolve/push/candidates_all.json: all 148 ids are already SOLVED on the
  site (checked /api/problems/<id> for every id; solvers caa1982, jleguina, justusklocke-cloud, ...).
- Whole candidates_all.json (2,597 ids): only 1 id (oeis-a007780) still lacks statements/<id>.lean on
  upstream main (shallow clone of main at 00:04 UTC). The list is exhausted.
- data/extra2.json: only 170 OEIS rows lack a statement on main; nearly all are open/infeasible
  (Goldbach/Collatz/prime constellations, English number names, Tchuka Ruma sporadic terms, ...).
- Pivot: looking for proof-only targets among the 6,157 OEIS statements on main without
  proofs/<id>.lean (proof-only results go to pairs/<id>/proof.lean with meta.json notes
  "statement on main", to be filed as single-file PRs titled with the id).
