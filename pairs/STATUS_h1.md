# Helper h1 status (slice 288..747 of candidates_all.json)

10 Dec 00:40 UTC: the whole slice is already done upstream. A fresh clone of
lefttosolve2/open-math-agents (main at 10 Dec 00:04 UTC) has proofs/<id>.lean for all 460 ids,
and for all but 22 of the 2597 ids in candidates_all.json (those 22 have statements on main).
So candidates_all.json is stale for every helper.

Remaining OEIS pool (main at 00:04 UTC):
- 169 catalog OEIS ids have no statement on main; every tractable-looking one already has
  open rival statement/proof PRs (a230059, a131649, a121254, a359568, a089574, a121065, a007780...).
- 6157 OEIS statements on main have no proof; 3292 of them have no open PR with the id in the
  title (search of 8,897 open oeis PRs). After dropping primes/digits/asymptotics, 895 remain;
  they are the research tail (Sun conjectures, finiteness claims, asymptotics).

h1 continues on that no-PR pool (statement already on main => proof-only items, stored as
pairs/<id>/proof.lean with meta.json saying the statement is on main).
