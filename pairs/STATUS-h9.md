# Helper h9 status (10 Dec 2026)

Work list: mse_free idx 0..54, then mo_free idx 299 down to 150.

## MSE idx 0..54 (all triaged, nothing provable)
- Easy ones flagged by review (content/open_review.json, desk 409 statement_under_review), skipped:
  mse-209470, mse-3385196, mse-2069657, mse-2066932, mse-4781908, mse-1542692, mse-4655227,
  mse-100293, mse-4906692, mse-4499061.
- All other 45 are open research questions (Bunyakovsky, Brocard, Grimm, Conway 99, Steiner S(6,9,45),
  Fortune, snark theorem, Reix test, abc variants, ...). Notes:
  - mse-4806891 (midsquare): no natural solution with a,b,c <= 400.
  - mse-4941096 (digraph on Z): no translation-invariant counterexample with steps <= 9; general case open.
  - mse-3043380: false for n=5 by Jacobian theory (F_5 has no elliptic quotient); not provable in Lean now.

## MO idx 299..150
Triage done for all 150 (15 flagged by review; ~65 have open rival PRs; the rest checked).
- Easy ones all had a pending rival proof (desk 409 proof_pending): mo-480250, mo-217654,
  mo-146571, mo-28358, mo-209515, mo-38044, mo-349009 (and others with 1-3 rival PRs).
- mo-269278 (sum of two unit-hypotenuse triangle areas equals a third): no solution with
  x, y, z of height <= 450 (hash search) nor with x, y <= 180 and any z (rational-root test).
  Reduces to points on a genus >= 3 fibration; released.
- mo-146359 (signs making all coefficients in {-1,0,1}): exhaustive DFS finds sign choices up to
  degree 38+; sign choice independent of the part size is impossible beyond degree 81 (exhaustive).
  No construction found; released.
- mo-501564, mo-325358: open (Prunescu Question A; Sun's coset-cover question); released.
- mo-513120 (subtract-a-prime-divisor game): no counterexample up to 3e6; open.
- Remaining zero-rival ids are research level (RH-equivalents, Conway/Moore graphs, homotopy, ...).

## Extension: MO idx 449..300 (beyond the assignment, nothing else to do)
- Easy ones pending already: mo-438697 (PR 239034), mo-229030 (PR 241776).
- mo-198749 ((2,3,7;10) alternating quotients): GAP low-index search, none of index <= 50.
