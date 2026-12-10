# Helper h6c1 status (10 Dec 2026, slice: pairs/h6_pool/mo_free_unflagged.json, index % 3 == 0, 535 ids)

Checker set up at ~/oma (formal-conjectures 9097e2f90e66, ready 02:05 UTC).

## Result so far (02:45 UTC): no proof pushed
- Slice triage: theorem statements of all 535 ids read (one-line dump) plus titles. Almost all are open
  research questions (RH/GRH, Goldbach-type, Tarski monsters, o-minimality, PDE, Banach spaces...).
- StackExchange API (questions endpoint, all 535 ids): only ONE has an accepted answer (mo-415812,
  Chabauty-Coleman on y^3 = x^4 + x + 1: not Lean-feasible). The rivals' sweep already took the answered ones.
- So this pool is the hard residue; expect ~0 provable ids. Desk probes skipped (no id reached proving stage).

## Ids checked numerically (no counterexample, so no disproof; all look open)
- mo-131973 (p | sum k^k iff p in {17,19}): only 17,19 for p < 12000.
- mo-503999 (1001 only palindrome = product of 3 consecutive primes): none other for primes < 3e6.
- mo-461219, mo-183108, mo-363012 (x,y < 20000), mo-470571 (n < 3000), mo-516513 (557 odd primitive abundant
  n < 3e6), mo-490051 (all union-closed families n <= 3, 2e5 random n = 4..7): no counterexample.
- mo-375295 (four Pythagorean couples, a1b1+a2b2=a3b3, a4b4=a3b3+a2b2): no c <= 3e6 (all c, not only
  4-rep ones); equivalent to double points with sines s1, s2, s1+s2, s1+2s2: same family as mo-245688.
- mo-245688 (y1, y2, y1+y2, y1-y2 rational sines): none with common denominator <= 2e6, nor heights < 60.
- mo-336352 (n^2 = c(4ab-a-b)-b, 3 | n): n odd has a=1, b=(n^2+1)/2, c=1; n = 0 mod 6 needs a divisor
  of (4a-1)n^2+a in fixed residue classes (Erdos-Straus-like; smallest a varies 2..20 for n <= 400): open.
- mo-296166: MO comment: verified below 2^65; open.
- mo-412623 (Recaman digit-count iteration): all n <= 2e5 become periodic within 24 steps; no proof idea.

## Skipped (open / research-level / no Mathlib theory), by theme
Everything else in the slice: open number theory (prime patterns, Diophantine, Fibonacci, Bernoulli),
group theory (Kaplansky, Tarski monsters, profinite), analysis/PDE/Banach, algebraic geometry, set theory,
complexity. No formalization quirk found that makes a statement false or trivially true.

## Also looked at (02:45-03:00 UTC)
- mo-423065, mo-129185, mo-316921, mo-52552, mo-148854, mo-165467 (finite/infinite group questions): MO
  has no accepted answer; constructions or CFSG-level arguments needed.
- mo-313312 (p^2 | prodQR + prodQNR, p = 1 mod 4): asker searched to 4e5; chance of a hit below 2e6 is
  about 6% (sum of 1/p), and a Lean check at that size needs a QR-set bridge: not attempted.

## Recommendation for the main session
This slice (index % 3 == 0 of mo_free_unflagged.json) holds no id a helper can prove in an hour.
Better use of helper time: pending rival statements (snipes) or OEIS pairs, not this residue.

## mo-445553 (priority from parent): dropped, no lease taken
F(p^e) = e*p, so power families (c = q^e, b = c - 1) lose a factor e*q that cancels the p-adic gain of b.
For a = 1, the only c <= 2e7 with F(c-1)F(c) < c is c = 57122 (239^2 + 1). An infinite family needs
c > rad(abc) * (product of exponents), beyond known elementary abc constructions: looks open.

## Task 2 (from parent h6): mo_unformalized_answered.json indices 1200..1266 (67 ids)
All have easy_tags 0. Topics: PDE regularity, topos/higher category theory, Hodge theory, algebraic geometry
(Hilbert schemes, flag varieties, stacks), symplectic/Floer, Lie theory, representation theory, operads,
Sobolev traces, stochastic calculus. Also checked by reading:
- mo-430649 (Busy Beaver variant): the answer is a sketch (universal TM composition); formalizing needs a TM
  framework with state/write counts: many hours, not 1 h.
- mo-177045 (vanishing minors), mo-206792 (Ord + Mon -> Cat), mo-269569 (pi_1 of open sets in R^3, R^4):
  imprecise questions, or the answer says open.
No id in the slice fits the 1-hour statement+proof budget; no desk leases taken.

## Task 3 (from parent h6): prebuild proofs for rival statement-only PRs
- Watcher: scratchpad watch/loop.sh polls open PRs titled statement*/[batch] every 4 min (from 02:20Z).
- STAGED pairs/mo-62068/disproof.lean for #241210 (YevhenDiachenko0): accepted 30 s, genuine 'no'.
- Older open statement-only PRs (37 ids with no proof PR), triaged:
  * mo-136671, mo-137395, mo-139401, mo-162695 (meat-daemon): ids not in data/extra3 MO index: lint fails upstream (dead).
  * mo-316562 (metrics on [0,1] vs a Lipschitz homeomorphism): answer looks like NO (hairpin metrics), but
    constructing that metric in Lean is hours of work: skipped.
  * mo-255229 (beta-integral guess): probably false; a disproof needs explicit rpow integral bounds (~2 h): skipped for now.
  * the rest (mo-71643, mo-90076, mo-384591, mo-473058, mo-248225, Delange, Schubert, ...): research-level.

## oeis-a052281 (assigned by main via h6, 03:10): given up after 15 min
Brute force in C (n <= 30) reproduces the OEIS data and the claimed g.f. exactly (a*den - num = 0 through degree 30),
so no disproof. A proof needs a structural lattice-point count of a semilinear set (symmetric AND lex-least under
576 permutation pairs) in a 6-dim cone: an Ehrhart-type quasi-polynomial with period 36. Far beyond 2 h.
Desk lease taken at 03:13 and released at once.

## Task 5 (from parent h6, 03:15): arXiv batch5 lines 1..34 (statements merged on main)
Desk at 03:20 UTC: 26 free, 5 proof_pending (1901.03787, 1912.08734, 2003.06867, 2203.12077, 2210.03789),
3 reported_solved_elsewhere (1809.05975, 2208.07418, 2308.16885).
Provable-as-written ones were all already taken:
- arxiv-2203.12077 (RM(1,4) coset weight enumerators; finite, verified in Python): proof_pending #241821.
- arxiv-1912.08734 (sup of |e^{-i tau w} - 1| = 2|sin|): proof_pending #240615.
- arxiv-1901.03787 (Lemma 4.13, pointwise Finsupp arithmetic): proof_pending.
Free ones checked for counterexamples (none found):
- arxiv-2205.12017 (sequenceability of every A without 0 in any abelian group): all subsets of Z2^3, Z3^2, Z4xZ2 sequenceable.
- arxiv-1908.05879 (tree multiset dimension: md + diam <= n + 1): holds for all trees n <= 8.
- arxiv-2005.01272 (Andrews-Beck type congruences mod 11/13): first three hold for n <= 3: open q-series conjectures.
Overstated (formalization stronger than the paper; flag for the user, do not build):
- arxiv-2107.03197 states that NO perfect triangle exists (all three medians and the area rational): famous open problem;
  the paper treats two rational medians.
- arxiv-1809.05975 states Hadwiger's conjecture for every t (the paper: K_9^= minor, t = 9 only); desk says solved elsewhere.
- arxiv-2205.12017 states the sequenceability conjecture for all abelian groups (the paper: weak version, cyclic groups).
Everything else in lines 1..34: research-level (PDE, probability, topology, analytic number theory, knots): skipped.
No proofs built from this batch.

## Task 6 (from parent h6, 03:25): OEIS batch oe08 (70 ids): 0 buildable
Desk: 65 free, 2 proof_pending, 3 solved elsewhere (oe_desk.txt in scratchpad).
- oeis-a165686 (g.f. identity, purely algebraic): TRUE (verified to 60 terms) but 2 open rival proof PRs (#243171, #243168): skipped.
- a179406/a179784-6/a179790-5/a179798/a179800/a179812-4 (record minima of x^k - y^2): no x beyond any listed record
  beats it (k=5 to 3e5, k=7 to 1e5, k=9 to 2e5, k=11 to 2e5, k=13/15 to 1e5): Hall-type, open.
- a135528 = Gilbreath's conjecture; a145606/a181471 assume EffectiveABC (c < rad^2, believed true): open.
- The rest are infinite/asymptotic claims (digit-restricted squares, prime gaps, sequence bijectivity, finiteness):
  no finite or definitional shortcut found.

## Task 7 (parent h6, 03:40-04:30): slice3 steps, closable slice3, oe65-67 counterexample hunt
- slice3 steps (later declared lone-step = 0 pts): oeis-a110077.R1.H1 accepted, staged as BACKUP behind rival batch #242739.
  oeis-a279027.R1.H1 (Goldbach-type to 40000, 10 decide+kernel chunks, about 12 min check): its full check was OOM-killed
  by a parallel search; lone step (H2 open), not re-run.
- closable slice3 (i%4==1, 15 reductions): none buildable (a217157 uses adjacent digits, so no pigeonhole; a238194 needs
  squarefreeness of n^n-sized numbers; rest open or infinite).
- oe65-67 margin hunt (no hits):
  * oeis-a387760 (64*3^k +- 1 twin primes only k = 1, 7): none for k < 4000 (run to 30000 in progress).
  * oeis-a373348 (k = pq terms only 206, 500015): m must be p^(p-1) q^(q-1); exact digit search for every prime p <= 59
    (q near 10^p): only the 2 known. A hit for p >= 17 would not be kernel-checkable anyway.
  * oeis-a395477 (no semiprime with 542 partitions): none for n <= 400000; counts near 542 only around n = 13k-30k.
  * oeis-a400690 (a later prime cluster with gaps <= 8 spanning > 111): no later cluster spans even 80 below 3e8.
  * oeis-a326381 is Goormaghtigh's conjecture (open); a338566/a338567 finite lists look true (gap-product argument).

## Task 8 (main 04:55): 11 statements on main, desk-gated 04:50 UTC (all leases released at once)
- arxiv-1901.03787: proof_pending (#240723).  mo-482126, mo-370686, arxiv-2209.12142, mo-437908: proof_pending.
- arxiv-2502.04540 (cops and robbers on Cayley graphs, weak win): research.
- arxiv-2507.12737 (Total Coloring Conjecture, planar max degree 6): open conjecture.
- arxiv-2601.17314 (equivariant inverse Z-polynomials, Gao-Li-Xie Conjecture 1.4): research.
- mo-454454 (word length for m-transitive permutation sets), mo-509392 (domino paths): research (seen in slice 1).
- mo-516909 (a prime with 3^(p-1) = 1 mod p^3): neither known Mirimanoff prime (11, 1006003) works; open search problem.
- 05:25 hunt ids: mo-19486 proof_pending (#241483). mo-19944 (symmetric unshellable triangulation of a tetrahedron):
  existential; known unshellable balls (Rudin) need about 40 tetrahedra, and verifying IsTriangulation over the reals is far
  past 30 min; lease released (too_hard). Not a counterexample-hunt target.
- 05:40 hunt ids: mo-403116 (finite group, H^2(G;Z/2) != 0 but H^4 = H^5 = H^6 = 0): needs mod-2 group cohomology computations
  that Mathlib can't do; released. mo-407089 (maximal Ramsey colorings): every case with some a_i = 2 reduces to 2 colors
  (true); the first real 3-color case (3,3,3) holds (Clebsch colorings, alpha = 5 = R(3,3)-1); any Lean disproof would need
  exact multicolor Ramsey numbers. Released.
- 06:00 old-PR prebuilds: mo-151545 (#228490, flatness iff relation lifting) and mo-149138 (#228274, bundle metrics imply
  paracompact; long-line counterexample likely but needs bundle theory): both too hard, not built.
- oeis-a387760 search (64*3^k +- 1): no hit for k < 4000; the run toward 30000 hit the 2 h limit with no hit printed.

## Task 9 (main 06:28): old statement-only rival PRs, sub-window 2026-12-02 06:00-11:59 UTC
- Open PRs in window: 583 total; 344 single-id titles after author/exclude filters.
- Statement-only test: 224 have a proof in the same PR, 97 have no statement file (proof PRs), 14 already on main,
  9 statement-only.
- Rated 7+: 3 (mo-128756 Ellis-Numakura = Mathlib exists_idempotent_of_compact_t2_of_continuous_mul_left; mo-65029 Egorov;
  mo-145804 LSeries moebius = 1/zeta), but each has a rival PROOF PR by the same author (#181617, #181517, #182311): skipped.
- Others (arxiv-2508.09609 Navier-Stokes, arxiv-2001.09137, arxiv-1903.10072, mo-366757 sqrt(p) equidistribution,
  mo-92437 class numbers, mo-178643): research. Staged: 0.

## Task 10 (main 06:40): AndrewG179's 1 Dec statement-only PRs (statements NOT on main): 6 staged of 10
- STAGED (check.sh accepted, overlap OK, no rival proof PR):
  mo-333751 (#169337) proof; mo-125266 (#169648) proof; mo-353186 (#168099) proof (statement = 'no dual' negative form);
  mo-255029 (#170050) proof; mo-308539 (#167965) proof; mo-77153 (#165764) DISPROOF (docstring: false for A = B = Z/4).
- mo-218026 (#167776): FALSE AS WRITTEN via strictness (formalization gap, not built). GCF asks s ⋙ p = b strictly.
  Counterexample: E = indiscrete groupoid on {0,1}, D = 1, p : E -> 1, q : D -> E picks 0. p and q ⋙ p are GCF
  (groupoids over 1), but q is not: lifting alpha : 1 = q(*) needs s with q(s) = 1. Report to the user only.
- mo-304096 (#168481, 3D Pascal configuration), mo-396536 (#168339, no Meyer constant on Gaussian Lp: needs explicit
  Lp-norm blow-up family), mo-470507 (#166253, homotopy testing with compact Hausdorff spaces): beyond 20 min each, not built.
