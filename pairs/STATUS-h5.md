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
