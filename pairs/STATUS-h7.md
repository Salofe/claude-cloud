# Helper h7 status (slice 1060..1207 of lefttosolve/push/candidates_all.json)

10 Dec 2026, ~01:20 UTC.

- Slice exhausted: all 148 ids (A250390..A269778, Barker/Hardin array families) are already SOLVED on the
  site (checked /api/problems/<id> for every id; solvers schulzee, jleguina, ...). They all have statements and
  proofs on upstream main (fresh clone 10 Dec 00:04 UTC). Same finding as h1/h3/h5/h6/h8.
- Remaining pools checked:
  * data/extra2.json: 168 OEIS rows without statement, all research-level or with rival PRs.
  * 6,157 OEIS statements on main without proofs; 3,289 have no open PR with the id in the title
    (scan of all 8,896 open oeis PR titles); after removing primes/digits/asymptotics etc. ~640 remain, all
    research tail (Sun representation conjectures, permutation/sequence-appearance claims, ...).
  * A formalization gap: statements/oeis-a029766.lean (unary-binary trees) counts labelled trees with
    max degree <= 3 times a root: 9 at n = 3, but the formula gives 12 (OEIS data 12). The statement is
    false; a disproof is a formalization-gap disproof (needs the user's OK, U4). Rival PRs 214875, 154882
    are already open on that id.
- Pivot: MathOverflow questions without statements (data/extra3.json.gz), my partition id % 6 == 1
  (h6 announced id % 6 == 5). Scanning all ~50k open PR titles first to avoid ids that rivals already filed
  (e.g. mo-306781 Gray codes for combinations already has 2 open PRs by zarnab222-dev).
