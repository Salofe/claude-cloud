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

## Update ~02:40 UTC: snipe prep for rivals' statement-only PRs

Fresh pairs are not available (see above), so I switched to CLAUDE.md play (1): prove rivals' pending
statement-only PRs so the main session can file the proof the moment each statement merges (filing
earlier is rejected as filed-early). Scanned all 49,939 open PR titles (scratch list) and fetched PR heads
with git. Each prepared proof is under pairs/<id>/ (proof.lean, rival_statement.lean, meta.json with the
statement PR number and the "file only after merge" rule). All passed the local official check.

| id | rival statement PR | notes |
|---|---|---|
| mo-424795 | #236102 (meat-daemon-404) | 2x2 Hermitian eigenvalues |
| mo-124552 | #236100 (meat-daemon-404) | truncated SVD Frobenius identities |
| mo-55995 | #236051 (meat-daemon-404) | finite subgroups of GL2(C): det root of unity, invariant form |
| mo-499982 | #159291 (brandonbodily) | CapturedKiller max = N-1 |
| oeis-a324249 | #241160 (bigdegenenergy) | finite Collatz computation |
| oeis-a147638 | #241191 (bigdegenenergy) | DISPROOF of a mistyped statement: needs user OK (U4) |
| oeis-a036492 | #241152 (bigdegenenergy) | DISPROOF of the misprinted formula: needs user OK; id settled elsewhere (low value) |
| oeis-a222072 | #241193 (bigdegenenergy) | real proof (zeta(2), zeta(4)); id settled elsewhere on the site (low value) |

Caveat: these statements may be flagged in human review (several only loosely match their source), and
some statement PRs are days old and unmerged. File each proof only if its statement merges unchanged.
