# Helper h6c3 status (10 Dec 2026)

Slice: pairs/h6_pool/mo_free_unflagged.json, index i % 3 == 2 (534 MO ids). Checker set up at ~02:40 UTC
(formal-conjectures 9097e2f90e66).

## Result: no proofs pushed (02:00-03:10 UTC triage)
- Read every statement (comment-stripped, sorted by length); asymptotic/analytic ones (Tendsto, ~, transcendence,
  measure theory, manifolds, categories) skipped on sight.
- StackExchange API (questions endpoint, 6 calls): 0 of 534 questions have an accepted answer; 455 have no answer at
  all. Every answered one checked (303516, 230473, 326138, 472452, 181683, 294527, 179168, 385747, 515744, 368401,
  514297, 9731) only has partial results or heuristics. The slice is open research problems.
- Witness searches (all negative):
  - mo-415350 (x^3+1 = (x-k)y^3, 0<k<x): none for x < 200000 (search may have stopped early at the 600 s timeout).
  - mo-514297 (x^4+3y^4 = z^4+t^4): none with all < 1500 (MO answer: none <= 2500 either).
  - mo-409340 (y^2 = degree-12 poly, x != 0, +-1): none with |num| <= 2000, den < 400.
  - mo-490792 (n^6+6^n never prime): even n, odd n not divisible by 7 (factor 7), and 3 | n (sum of cubes) are easy,
    but n = 161, 245, 259, 329, 385 have no prime factor < 1e5: no covering, so it is open.
- Looked at and skipped as research or infeasible computation: mo-309010 (3-MOLS(10) search), mo-514640 (lower bound
  needs search over 9-subsets of 1296 words), mo-393993, mo-199861, mo-470376, mo-515132, mo-371297, mo-282159
  (doubly exponential growth), mo-391906, mo-9731, mo-389960 (the floor division in the statement does not make it
  easy), mo-385747 (the MO proof only covers n <= 10^11111), mo-326138 (MO evidence says the statement is false;
  proving unboundedness looks infeasible), mo-179168 (the dimension-n case is the Alon-Tarsi/Jaeger problem).
- Formalization-quirk falsities found: none.

## Parent priority ids (desk probe 03:15 UTC, no leases taken)
- oeis-a341920: 409 proof_pending (PR #240221, since 9 Dec 17:08).
- oeis-a216714: 409 statement_under_review (flagged in open_review.json).
- oeis-a006415: 409 reported_solved_elsewhere (and trivial as stated: main is `a n = <its own definition>`).
- oeis-a147642: 409 proof_pending (#240334 M00M00M00; also open #163054, #131370). Skipped.

## Unformalized answered MO, slice 1267..1333 of lefttosolve/push/mo_unformalized_answered.json (03:25 UTC)
- All 67 ids are research-level questions in fields with little or no Mathlib coverage: algebraic/derived geometry,
  higher categories, homotopy theory, PDE, differential/symplectic geometry, moduli, Lie theory, K-theory, SPDE,
  definitions ("what is ..."). None is elementary (the only borderline tags: trigonometric-sums mo-201144,
  spherical-geometry mo-70103, computational-geometry mo-317195, which are analysis/topology questions with no finite
  or short proof). No desk probes were spent; no statements written.
