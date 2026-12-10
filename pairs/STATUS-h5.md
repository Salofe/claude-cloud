# Helper h5 status (slice 2128..2596 of lefttosolve/push/candidates_all.json)

Checked 10 Dec 2026 ~00:40 UTC against a fresh clone of lefttosolve2/open-math-agents (main at
Wed Dec 9 23:52 UTC):

- All 469 ids of the slice already have statements/<id>.lean on upstream main; 460 also have
  proofs/<id>.lean. Example: oeis-a269760 was proved by PrimordialAA in PR #22480 (28 Nov).
- The 9 with a statement but no proof (a286430, a126326, a087970, a396354, a016729, a279141,
  a279142, a338024, a399492) all have open rival proof/reduction PRs: nothing to file.
- Whole candidates_all.json (2597 ids): only ONE id still lacks a statement: oeis-a007780
  (idx 14775, Tchuka Ruma), in another helper's slice.
- Site catalog data/extra2.json: of 18452 OEIS conjecture rows only 170 lack a statement
  (169 outside candidates_all, listed in pairs/unstated_oeis_rows_h5.json). They are the hard
  leftovers (Goldbach-type, primes, packing, undefined notions). None looked feasible in 90 min.
- Site search (/api/problems?q=...&limit=200&offset=...) for unproved, unpending, unclaimed OEIS
  statements found ~1400, nearly all genuinely open (prime/Goldbach/digit problems).

Note for the desk: /api/problems/<id> has no `solved` key; a solved problem shows a non-null
`solution` object, and a formalized one a non-empty `lean` field. desk/next with kind=formalize
returns 404 not_found_or_already_formalized for formalized ids.

## MO slice idx 1200..1499 (mo_free.json), 10 Dec 01:05-02:30 UTC
- 27 accepted proofs staged under pairs/mo-*/ are all of FLAGGED statements (desk 409
  statement_under_review) or have a rival proof pending (mo-215359, PR #239576): none can score.
  Also proved locally (not staged, flagged): mo-236203 (Pos^3 = Pos).
- 264 unflagged ids remain; all are research-level (open conjectures, analysis, topology).
- Counterexample searches, all negative (no disproof found):
  mo-450427 (n <= 14 exhaustive), mo-515132 (n < 400: only 18, 19), mo-337981 (m < 20000),
  mo-347464 (even a,b < 400), mo-239499 (odd n < 200001), mo-301581 (n < 100000),
  mo-437635 (q < 200000), mo-332147 (n < 100000), mo-495190 (n < 30000), mo-188826 (n < 20000),
  mo-207565 (k < 1490), mo-243771 part 1 (p < 3000).
- Pending/solved elsewhere per desk: mo-233553, mo-509005, mo-128433, mo-19486 (proof_pending),
  mo-112626 (reported_solved_elsewhere).

## mo_unformalized_answered.json idx 800..999 (10 Dec ~02:50 UTC)
- All 200 titles screened; none has an elementary, complete answer formalizable in about an hour.
  The slice is graduate-level: algebraic geometry, homotopy theory, K-theory, symplectic and
  Riemannian geometry, representation theory, plus soft or reference questions (easy_tags = 0 for all).
- Read in full (question and answers): mo-265431, mo-179660, mo-19605, mo-353486, mo-360590,
  mo-411941. All answers are partial, heuristic, or rely on theory Mathlib lacks
  (Vasconcelos regular sequences, Brownian exit times, elliptic-curve dynamics, lattices over orders).
- No statements were filed and no leases are held.
