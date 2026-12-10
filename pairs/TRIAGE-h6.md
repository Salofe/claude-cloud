# h6 triage log, 10 Dec 2026 (desk checks 00:30-01:30 UTC). Skip these unless you have a new idea.

## Pools
- candidates_all.json: 2596/2597 ids already have statements/<id>.lean on upstream main (only oeis-a007780 lacks one).
- data/extra2.json OEIS rows without a statement: 170 (mostly research); MO/arXiv/MSE rows without a statement: research
  or soft questions. Unproved statements on main: oeis 6157, mo 2678, arxiv 668, mse 163, wp 253, opg 199.
- desk/next?problem=<id> answers proof_pending / statement_under_review / reported_solved_elsewhere quickly; use it.

## Done
- oeis-a121255 proof (pairs/oeis-a121255), oeis-a121254 pair (pairs/oeis-a121254).

## Checked and skipped (reason)
- oeis-a016729 (2 rival PRs + solved elsewhere), a188541/a221834/a213687/a330191 (proof pending; a221834 is FALSE at n=8:
  111 vs 110), a076869/a350417/a143105/a202055/a283882/a007478/a396354/a389614 (table/vacuous: flagged or skipped per U4).
- OeisA107247 (next prime in nonacci square sums: none for n<=2000), OeisA197630, a065069 (needs squarefree Fib(10603)).
- a279141-4, a284024-7 (2D CA codes 137/782: no tractable invariant), a103469 (for all n = no nontrivial Collatz cycles),
  a290735, a346119, a386703 (research), a394752 (octal .404: Grundy values grow, no periodicity certificate),
  a245621 (needs 7t^3+12t^2+8t+2 never a cube: Thue equation, point t=-1 kills congruence arguments),
  a070931, a075127, a221471 (Diophantine classification), a065026 (greedy sum/product), a164735 (Kaprekar), a059928
  (needs infinitely many primes), a357082, a143586, a146123/a146126 (2D block-sum arrays: big structural classification),
  a052281/a333886 (orbit counts), a397153, a338024, a369831.
- arxiv-2603.17434 (Chebyshev-U coincidences), arxiv-2012.06160 (rational points), arxiv-2401.00066/2509.01602/
  2203.12077/2106.11568/2608.14910 (pending), arxiv-2006.10209 (solved elsewhere).
- mo-314229 (oblong tilings; see lefttosolve/moonshots/mo-314229-oblongs), mo-212985, mo-41345, mo-302507, mo-199861,
  mo-295408, mo-514297 (no solution x,y<=3000), mo-406938 (none a,b,c<40), mo-415350, mo-245688 / mo-269278 (no small
  rational points, heights <= 90), mo-117877/mo-33359/mo-468519/mo-233553/mo-94992/mo-512428/mo-284251 (pending),
  mo-23916/mo-70548/mo-472150/mo-223803/mo-314219/mo-331279/mo-324503/mo-408581/mo-442447/mo-169218/mo-351457 (flagged).
- wp-minimum-overlap-problem, wp-...-minimal-puzzle (sudoku 40 givens), wp-simple-continued-fraction, wp-tammes (flagged).
