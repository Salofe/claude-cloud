# Helper h11 status (10 Dec 2026)

Work list: mse_free idx 110..163, then mo_free idx 899 down to 750.

## MSE idx 110..163 (triaged 01:40 UTC)
- Feasible-looking ids all return desk 409 statement_under_review (proofs not credited), skipped:
  mse-2084716, mse-122690, mse-698138, mse-4269988, mse-298217, mse-3131506, mse-903936, mse-253518,
  mse-3145465, mse-5102549, mse-4782732, mse-5011086, mse-511378, mse-2271294, mse-4265002, mse-1726236.
- The rest are open research questions (odd perfect numbers, Goldbach/twin-prime variants, Giuga,
  Brocard-type, Legendre-type, x^4+y^4+1=z^2, 0/1-digit odd squares, ...): not attempted.

## MO idx 899..750 (probed 01:50-02:05 UTC)
- Desk: 31 proof_pending, 16 reported_solved_elsewhere, 16+ statement_under_review; the remaining free
  ids are research-level (derived categories, flows, Lindelof P-spaces, open NT conjectures).
- Leased and released as too hard: mo-299705 (no known factorization; unanswered), mo-80550 (open,
  checked to n=675), mo-364015 (open existence of an equivariant smooth map), mo-144208 (only partial
  mod-8 answer).
- mo-391223 (dlog without gcd(g, p) = 1, false at p = g = D = 2) already has a pending proof PR: skipped.
- Note: the account holds at most 10 desk leases in total (too_many_leases); a bulk probe briefly held 10,
  released at once.

## Beyond the assigned range (02:10-03:00 UTC): MO idx 900-2100, easy-looking statements only
- statement_under_review: mo-84207, mo-141322, mo-513707, mo-124111, mo-179424, mo-49878, mo-472150,
  mo-160467, mo-420184, mo-345785, mo-34968, mo-352596, mo-291080, mo-369735, mo-510456, mo-462557,
  mo-160530, mo-59432, mo-275343, mo-194855, mo-346123, mo-379877, mo-263432, mo-297439, mo-43774,
  mo-410216, mo-206211, mo-250617, mo-291012, mo-404528, mo-455425, mo-217567, mo-280908, mo-236806,
  mo-345970, mo-250671, mo-458564, mo-374371, mo-214871, mo-458321, mo-426829, mo-424665, mo-85443,
  mo-228220, mo-391547, mo-396048, mo-139299, mo-31315, mo-193485, mo-175738, mo-94143, mo-31920,
  mo-270860, mo-425498, mo-307567, mo-138287, mo-352095.
- proof_pending: mo-215359, mo-51819, mo-94992, mo-234913, mo-509005.
- Leased, triaged, released (open research): mo-85863 (q-binomial positivity, no answers), mo-342609
  (no odd solutions for R < 60, n < 4000; no proof known), mo-262380, mo-265770 (Whitehead asphericity),
  mo-366052, mo-41345 (formula verified numerically for n <= 5, k <= 2; general proof = big
  inclusion-exclusion formalization), mo-514297 (no solution up to 3000 here; others searched to 1e7),
  mo-212985, mo-347464 (no even solution with a,b,c,d <= 16000), mo-508919 (open, searched to 1e15).

## Proofs pushed (02:00-03:10 UTC), all accepted by the local checker
| id | rival | note |
|---|---|---|
| arxiv-2606.15086 | #242800 (bigdegenenergy, 01:53) valid | ours #242890 filed later |
| mo-217459 | #242813 (bigdegenenergy, 01:55) valid | |
| mo-260694 | #242806 (bigdegenenergy, 01:54) valid | |
| arxiv-2004.11704 | #242807 (bigdegenenergy, 01:54) valid | |
| arxiv-1905.11390 | #242944 (bigdegenenergy, 02:09) valid | also #127297 (ignaciobernardo, open since 30 Nov) |
| arxiv-2402.08262 | #242940 (bigdegenenergy, 02:09) valid | |
Lesson: the desk lease (200, othersWorking 0) does NOT reveal rival proof PRs opened minutes earlier;
bigdegenenergy files proofs of new statements within 1-2 min of the merge and sweeps arxiv ids. Run the
GitHub title search right before starting (and before pushing).

## mo_unformalized_answered.json idx 2000..2189 (02:40 UTC)
- Slice is research-level by title (schemes, K-theory, PDE estimates, Kahler geometry, operads...).
  Read question+top answer for the elementary-looking ones: mo-61999 (only a pointer to Hartman-Grobman),
  mo-418244 (answer is a sketch of an inductive plane construction), mo-344874 (no answer, just equations),
  mo-137841 (answer cites Q^tr(i) being PAC: needs PAC theory absent from Mathlib), mo-81223 (numerics),
  mo-50421 (cardinality remark, question vague). None formalizable as statement+proof in ~1 h. No desk calls made.
- Rival check of proof_pending ids (validity only): mo-215359 #239576/#127322 and mo-51819 #241123/#113377
  all accepted by our checker (no opening).
- mo-492780 (#243275): proof staged (accepted). Rival proof PRs #243242/#243245/#243260/#243268 were filed before the statement merged.
- mo-85401 (#243275): proof staged (accepted). Rival proof-only PRs were filed before the statement merged.
- mo-69164 (#243275): proof staged (accepted).
- mo-509182 (#243275): skipped. Needs S(S(b)*)* = b for Hopf *-algebras: convolution-inverse argument with conjugate-linear maps on tensor products. No Mathlib support; well over 1.5 h.
- mo-458595 (#243301): skipped. Functor-of-points isomorphisms, tangent charts, restricted Lie algebras and a UEA functoriality clause: very large.
- oeis-a307316 (#243301): skipped. Exact finrank of symmetric polynomials modulo momentum ideal = count of leafless multigraphs: research-level linear algebra.
- mo-171802 (#243351): skipped. Banach-space approximation theory (bounded approximation property, separability, l1(R)); Mathlib lacks it.
- mo-418953 (#243595): proof staged (accepted).
- oeis-a388851 (#243656): proof staged (accepted).
- arxiv-2101.08249 (#243656): proof staged (accepted).
- oeis-a347529 (#243556): proof staged (accepted).
- mo-476796 (#243595): proof staged (accepted).
- Pack 2 skipped: mo-204356 (part 1's truth unclear: with p=g, q=3g the Bohr set at alpha=1/g, tiny eps, N=4g has exactly 9 elements, so the stated gcd construction fails); mo-260524, mo-126478, arxiv-2502.19998, arxiv-2603.08378, arxiv-2606.03176, mo-390702, mo-419631, mo-159473, mo-384591, mo-509304, arxiv-2606.26440 (research-level or missing Mathlib theory).
