CHOSEN (harder-target phase, 03:15 UTC): mo-514243, mo-470571, mo-144208 (explored, none closed)
# Helper h3: slice 1208..1667 of lefttosolve/push/candidates_all.json

Checked 10 Dec 00:00-01:00 UTC against upstream main 7ebe19f (9 Dec 23:52 UTC).

- 459 of the 460 slice ids already have statements/<id>.lean upstream, and 453 also have proofs.
  candidates_all.json is stale for this range.
- The one id without a statement, oeis-a007780 (2-hole Tchuka Ruma), conjectures that no sporadic
  losing value exceeds 168. That is open, so no pair is possible.
- Site list (api/problems, source OEIS, 18435 items): only 153 lack a statement, and nearly all
  of those are research-level (primes, packings, constants) or vaguely defined.
- Stated but unproved OEIS items (about 6150): what remains is hard (Sun representation
  conjectures, prime and digit problems) or vacuous. The vacuous ones (a389614, a396354, a341920)
  already have 3 to 12 open rival proof PRs each and are not being merged.

Two pending rival statement PRs that the main session may want to look at:
- PR 241514 (statement oeis-a191996): `partialProduct` has the factor 2, but `twinPrimeConstant`
  uses factor 1 at p = 2. So the limit is 2*C2 (about 1.32), not C2 (about 0.66), and the Tendsto
  conjunct is false. A disproof is possible once it merges, but it is a formalization-gap disproof,
  so it needs the user's OK first (CLAUDE.md, U4).
- PR 238649 (statement oeis-a145819): the conclusion is satisfied by N = 0 (even, and never a sum
  of two positive terms), so the statement is vacuous. Proofs of vacuous statements are not being
  merged.

No pairs were produced by this helper.

## MathOverflow slice (mo_free.json idx 600..899), 10 Dec 01:20-02:00 UTC

- Searched open PRs whose title ends with each id: 155 of the 300 ids already have open rival PRs
  (proofs, batches or reduction steps). Every elementary id is in that group, e.g. mo-262054,
  mo-191601, mo-23916, mo-396107, mo-280031, mo-72801, mo-207708 and mo-424040, with 5 to 12 open
  rival proofs each. Their earlier PR numbers would win, so filing more proofs is pointless.
- The 145 rival-free ids are all research-level (open conjectures, topology, set theory, analytic
  number theory, Lie theory). Three looked elementary, but none is proved on MathOverflow:
  mo-299705 (unanswered), mo-303516 (only partial heuristics) and mo-379789 (no answers).
- No formalization-quirk disproofs were found in this slice.
No proofs produced.

## Re-check after the flagged-list correction (01:40 UTC)
- All elementary ids of the slice are in flagged_skip.txt (mo-262054, mo-191601, mo-23916,
  mo-396107, mo-280031, mo-72801, mo-207708, mo-424040, mo-152588, mo-338963), and the desk also
  answers statement_under_review for mo-351457.
- mo-168204 (infinitude of primes): the desk answers proof_pending (rival PR #240573).
- Leases taken and released as too_hard:
  - mo-9731 (102 pts): Lew's open problem, f(Z^2) = N.
  - mo-80550: injective up to n = 120 by brute force, but MathOverflow has no proof.
- Possible formalization-quirk disproof, NOT done (needs the user's OK): mo-391223 has no
  hypothesis on g. With g = 1 every input g^n % p^D is the same, while n % p^(D-1) varies when
  D >= 2, so no dlog exists.
- The remaining non-flagged ids are research-level (topology, operator theory, open number theory).

## mo_unformalized_answered.json idx 400..599 (02:00 UTC)
- None of the 200 ids has a statement upstream. All have question score 3-4 and 1-4 answers.
  Screened every title and read the question and answers for the 13 most promising ids
  (mo-168885, 117370, 230328, 55995, 185382, 435255, 151756, 60793, 484641, 46930, 77005,
  249888, 267112).
- None has a complete, formalizable answer:
  - Most answers are references, numerics, or "no answer, just numerics" (mo-484641, mo-77005).
  - Others are open-ended or soft (mo-230328, mo-168885, mo-435255, mo-55995), or the answer
    only asks for clarification (mo-117370).
- The rest of the slice is research-level probability, set theory, algebraic geometry,
  representation theory, or soft "reference request" or "why study X" questions.
- No desk leases were taken (none were needed).
No pairs produced.

## Snipe assignment h3 (snipe_assign.json), 02:15 UTC: rival statements read, none provable
- oeis-a104772 (#237172): decode(encode n) = n is equivalent to Goldbach (goldbachLo = 0 when there
  is no decomposition). Open. Skip.
- oeis-a099119 (#227247): "greatest k with S(k) = S(k-n)" for n <= 22 needs unbounded
  Kempner-function claims (the entry itself says conjectured). Skip.
- oeis-a227281 (#227247): least AP-k difference = k# for all k > 7 is an open conjecture. Skip.
- oeis-a235453 (#227247): no-three-in-line < 2n for large n (Guy-Kelly) is open. Skip.
- oeis-a261918 (#227247): every number is a sum of 3 base-5 palindromes is the
  Cilleruelo-Luca-Baxter theorem, a huge case analysis, far over 45 min. Skip.
- oeis-a360917 (#227247): longest induced path in P4 x Pn for all n is a structural
  combinatorics proof plus an extremal bound, too long. Skip.
- oeis-a363059 (#227247): infinitude of d(k^2) = d(phi(k)) is open (Dickson-conditional). Skip.
- oeis-a387201 (#227247): (32*3^k -+ 1 both prime) iff k = 4 has no covering set (searched
  moduli L <= 2880, including the primes 2591 and 2593), so it is open. Skip.
- oeis-a390367 (#227247): termination of the prime digit-edit walk for every base is open. Skip.
- mo-347062 (#228955): needs an explicit Artin algebra with reflexive J and fin.dim > 1, and
  projective-dimension computations Mathlib lacks. Skip.
- mo-353871 (#228955): Borel rank modulo the zero-dimensional sigma-ideal, descriptive set
  theory. Skip.
- mo-362487 (#228955): Borel maps preserving almost disjointness are bitwise on a dense set,
  a research proof. Skip.
No proofs produced.

## Second snipe batch (14 ids), 02:30 UTC
- mo-328417 (#225585): proof built at main's request and accepted locally against #225585's
  statement; staged in pairs/mo-328417 (commit 8d0c049). Older rival PR #186120 is also open.
- mo-390160 (#225914): Robba ring over Witt vectors, p-adic analysis. Research. Skip.
- mo-390611 (#225914): pro-representability of functors CommRing -> Type, categorical. Research. Skip.
- mo-288563 (#181666): Gaussian Wasserstein optimality of the half-space. Research. Skip.
- mo-402126 (#181666): continuous-time guardian reuniting stars, speed bound n-1. Research. Skip.
- oeis-a222066 (#181666): optimal sphere packing density in R^5 is an open problem. Skip.
- oeis-a342559 (#181666): needs exact Tammes-type optimal radii for n <= 120, which are open. Skip.
- oeis-a379732 (#181666): optimal packing of truncated tetrahedra is open. Skip.
- oeis-a399147 (#181666): crossing counts of nested regular polygons for all n, heavy geometry. Skip.
- oeis-a399821 (#181666): infinitely many maximal prime clusters (prime k-tuples) is open. Skip.
- mo-386516 (#225914): complete Boolean algebra embedding with rigidity, research (rival batch
  #187164 too). Skip.
- mo-381139 (#225914): covering of a CW complex without CW homotopy type, research (rival batch
  #186718). Skip.
- mo-181336 (#225914): spectral gap of iterated zig-zag products, research (rival batch #188094). Skip.
- mo-178695 (#225914): Hilbert C*-module correspondences, functional analysis. Research. Skip.
No proofs produced.

## Third snipe batch (8 ids), 02:40 UTC: all research-level, no proofs
- mo-487354 (#221011): Falconer-type distance-set dimension under real-valued measurability. Research. Skip.
- mo-514004 (#221011): bounded arithmetic / I-Sigma-1 model theory. Research. Skip.
- mo-58546 (#221011): smooth rigidity of conjugacies to Diophantine torus translations (KAM). Research. Skip.
- mo-261512 (#181348): periodic homogenization / geometric-mean cell problem. Research. Skip.
- mo-419384 (#190792): explicit uniform bound for zeta minus a partial sum on 0 <= Re s, needs
  analytic continuation estimates Mathlib lacks. Skip.
- mo-510564 (#198160): complexity of ECDLP with explicit encodings. Research. Skip.
- mo-55423 (#189387): the algebraic-rank disjunct is easy, but analytic rank >= 2 => a point of
  infinite order is a BSD-type open problem. Skip.
- arxiv-1804.01606 (#181666): asymptotic maximum of comparable pairs in fork-free families,
  extremal combinatorics paper. Skip.

## Erdős catalog variants (6 ids), 02:45 UTC: all still open, no lease taken
- Erdos418.odd_noncototient: every odd number is a cototient, a Goldbach-strength open problem
  (the main problem, infinitely many noncototients, is the solved part). Skip.
- Erdos418.density: positive lower density of the noncototients is open (the file says so; the
  Browkin-Schinzel result only gives infinitely many). Skip.
- Erdos457.one_sub: q(n, log n) < (1-eps) log^2 n for all large n. The counting bound (at most
  k * log(n+k) / log k primes > k divide the product) only gives (2+o(1)) log^2 n. The main
  problem's 2026 proof concerns the lower bound (2+eps) log n. Open. Skip.
- Erdos490.limit: existence of lim max |A||B| log N / N^2 is open (Szemeredi only gives the
  upper order of magnitude). Skip.
- Erdos967.finite: Yip's 2025 disproof needs infinite sequences; the finite case is open (stated
  so in the file). Skip.
- Erdos967.two_three_five: 1 + 2^-s + 3^-s + 5^-s != 0 on Re s = 1 is the case Erdős-Ingham could
  not decide (moduli 1, 1/2, 1/3, 1/5 can close a polygon, so no trivial obstruction). Open. Skip.

## Fourth snipe batch (11 ids, PRs #243093/#243206/#243207), 02:55 UTC: all blocked by rival proof PRs
- mo-480756: provable (pullback criterion via fibers, plus the discrete-to-indiscrete Bool
  counterexample), but rival PRs #243079 and #243238 are titled exactly mo-480756. Skip.
- mo-455320: provable (writer monad X x N: R a = (a, 1) is Kleisli-epi but never pure), but
  rival PRs #243167, #243169, #243181, #243185 and #131035. Skip.
- oeis-a298674: identity checked numerically (h <= 6, k <= 12, e <= 3, no counterexample), but
  rival PRs #243114, #243115 and #243117. Skip.
- mo-361417: constructible example C[x,y]/(xy, y^2) (heavy Lean), rival PRs #243157, #243158,
  #243160 and #243219. Skip.
- oeis-a192062: part 2 needs the iterated prime-quotient divisibility (research), rival PR
  #243182 among others. Skip.
- mo-124243 (rival #243063), mo-190488 (#243068), mo-207976 (#243085), mo-247953 (#243064,
  #243071), mo-272965 (#243078, #243087), mo-373917 (#243179): research-level, and they also
  have rival PRs. Skip.

## Harder targets on main (03:15-03:40 UTC): explored, none closed, no leases held
- mo-514243 (no line splits Pascal rows 2..n+1, without the 1s, into equal sums): unanswered on
  MathOverflow. Exhaustive search in C over all lines through two cells (any separating line can be
  moved until it touches two cells; collinear cells handled as prefix/suffix) finds NO split
  for n <= 40. A useful identity: with m = n+1, the half-sum is H = 2^m - m - 1, the bottom row sums
  to H + (m-1), and the rows above sum to H - (m-1). Each row splits into a prefix/suffix at an
  affine cut position. A proof would need 2-adic or size control of partial binomial row sums.
  Research-level; no proof route found in 20 min.
- mo-470571 (J(n^2+1) < J(n^4+1) for even n): the poser verified it to n = 10^6; I re-checked n < 3000.
  A counterexample needs J(n^4+1) < (n^2+1)^2, heuristic probability about n^-4, so very likely
  true but open (it implies n^4+1 is never a Wieferich prime). Skip.
- mo-144208 ((sum k^a)^b = sum k^c => (1,2,3)): the MathOverflow answer only handles n = 2, 3 and
  n = 8k-5, 8k-4 by size and mod-8 arguments; general n is open. A partial formalization would not
  close the statement. Skip.

### If someone resumes
- mo-514243 search code (C, about 40 lines): enumerate lines through cell pairs (i,j) with i,j the
  two lowest-index cells on the line; left-side sum plus prefix/suffix of the collinear cells,
  compared with half the total; 128-bit sums are fine to n ~ 60. It ran in the scratchpad, which is
  lost when the session ends; rewrite from this description. A proof idea to test: per-row
  cut positions j_r = clamp(ceil(alpha*r+beta)-1), with the sum of the partial sums F(r, j_r)
  required to equal 2^m - m - 1; look for a 2-adic obstruction.

## arXiv batch2 (67 ids, on main, no proof), 03:30-04:00 UTC
Read every statement. Most are open research conjectures (asymptotics, existence for all d,
analytic number theory, geometry). Flagged and checked:
- arxiv-2504.09429: PROVABLE as written (Lucas theorem gives parts 1-3; part 4 is a degree count
  using p | C(2n,n) for p <= 2n < 2p). But the desk says proof_pending (rival #241888,
  bigdegenenergy; also #115872). Skip.
- arxiv-2312.15656: false as printed (the paper's discrete Gronwall lemma drops the factor tau on
  sum beta). Counterexample: tau = 2, y = (0, 2, 0, ...), alpha = 0, beta = (1, 0, ...). This is a
  paper-typo / formalization-gap disproof, NOT built: the desk says reported_solved_elsewhere,
  and rival PRs #240398, #125611 and #123429 are open. For the user's decision only.
- arxiv-1906.05798 (no odd strong alpha number): took and released a lease. No odd counterexample
  for n <= 2*10^7 (C sieve), but the statement implies there is no odd perfect number
  (sigma(n) = 2n with omega >= 2 would be a counterexample), so it is open. Skip.
- arxiv-2012.06160 (rational points of the complete homogeneous curve for odd d >= 9): open beyond
  d = 5, 7. Skip.
- arxiv-2410.17379 (2-circulant ETFs for all d): open beyond d <= 165. Skip.
- Trivially-true-as-formalized: none spotted.
No proofs produced; no leases held.

## OEIS on-main batches oe00, oe01, oe02 (210 ids), 04:00-04:30 UTC: no provable entry found
- oe00: almost all are open conjectures, "probably finite" digit statements, or statements whose
  finite part hides an unbounded problem:
  - a074980: excluding x needs Mordell equations m^3 - n^2 = x.
  - a267969: k not in the data, e.g. 7, needs non-periodicity of a 5x+1 orbit.
  - a214321: needs growth of a Kelly-type sequence.
  - a147642: about 6.4M real-log merit comparisons.
  - a084826 and a084829: optimal ball packings.
- oe01: nothing provable. Closest: a074987 (some m != n with m <= 2n and phi(m) = phi(n)). It is easy
  for odd n (m = 2n) and n = 2 mod 4 (m = n/2), and for 4 | n there is a case chain
  (3 not dividing n: 3n/2; 3 || n: 2n/3; 9 | n, 7 not dividing n: 7n/6; 7 || n: 6n/7; ...) that
  does not close in general. The C check up to 5*10^6 finds no failure (max m/n = 2, at n = 1).
  Carmichael-flavoured; skip.
- oe02: representation-everywhere conjectures (Sun style), prime-gap and Collatz-type statements,
  P-recursive recurrences of order 16-28 (a271670-a271674, very large certificates), and
  open "finite list" statements. Nothing provable in 2 h.
- No formalization-gap or trivially-true entries noticed in these three batches.

## Deep-formalization arXiv list (9 ids), 04:40 UTC
- arxiv-2203.12077 (weight enumerators on AG(4,2), finite identity, feasible): desk proof_pending
  (rival #241821, also #241857). Skip.
- arxiv-2307.00440 (frieze / sqrt 2 recurrence lemma, feasible by induction with Ptolemy):
  desk proof_pending (rival #239561, also #97715). Skip.
- arxiv-2107.09272 (dynamical realization of countable left-ordered groups, about 3 h):
  desk proof_pending (rival #241819). Skip.
- arxiv-2303.07691: proof already on main.
- arxiv-2111.10976 (rational planes in hypersurfaces over C1 fields), arxiv-2112.01385 (uniform
  Turan density of tight cycles), arxiv-2302.12224 (arboreal gas / percolation, d >= 5),
  arxiv-2306.17377 (water waves), arxiv-2307.10325 (Wasserstein asymptotics of Brownian
  motion): deep research proofs, far over 3 h in Lean/Mathlib. Not gated, to save leases.
No proofs; no leases held.

## Closable reductions, slice0 lines 21-40 (05:00 UTC): none closable
- oeis-a217157.R2 (H1, H2): checked whether the tests make the steps vacuous. Python finds 1647
  five-digit prefixes with prefixTest false and 16859 residues mod 10^6 with sixDigitTest false
  (606 even). Failing prefix and suffix combine for arbitrarily long n, so the steps are the
  conjecture's unbounded remainder. Infeasible.
- Erdos835.erdos_835.R1.H2: needs a coloring of all 16-subsets of Fin 32 (about 6*10^8 sets),
  far past the kernel budget, and it is the construction itself. Infeasible.
- oeis-a352991.R1 (H1, H2): Kashihara's problem (no rotation of 1..m concatenated is a perfect
  power) in the remaining residue classes, i.e. the open conjecture. Infeasible.
- oeis-a305934.R1 (H1, H2): zero digits of powers of 3 for all large windows; open. Infeasible.
- oeis-a257534.R2: digit-structure remainder of an open digit problem. Infeasible.
- Green14.W_3_18.R1, W_3_20.R1, W_3_25_eq.R1.H2: van der Waerden-type bounds, SAT-scale searches
  over 2-colorings of [311]/[389]/[656], far past the kernel budget.
- OeisA217785.conjecture_2.R1.H2 (a prime in a polynomial range), Erdos1109.R3.H2 (an
  asymptotic bound), Arxiv.2501.03234 R2.H2 (an exponential-sum sign for all p), oeis-a145376.R2
  (a prime in a short interval), oeis-a216496/a084673/a216539/a373646/a373443 (finiteness of
  exceptional sets), oeis-a259783.R1.H2 (no recurrence of order < 92890, a huge linear-algebra
  certificate), mo-462360.R1.H2 (real-rootedness for all n, j) and oeis-a253647.R1 (finiteness
  of digit sets): open or research. Infeasible.
No steps built; no leases taken.

## Counterexample hunt, margin data (05:20 UTC): no hits, no leases
- oeis-a306227 (n = w + x^4 + T(y) + T(z), w <= 1, w <= x, y < z): exhaustive C count up to 10^8.
  Minimum representation count per decade: (0,10] 1, (10,100] 1, (100,1e3] 2, (1e3,1e4] 1 at
  n=3774, (1e4,1e5] 2, (1e5,1e6] 5, (1e6,1e7] 9 at 1072359, (1e7,1e8] 13 at 12864600.
  The margin grows like n^(1/4), so a counterexample is very unlikely.
- oeis-a306240, with the formalized count (x <= 2 only, x^9; also checked x^6 for part 3):
  minimum count per decade (1e3,1e4] 3, (1e4,1e5] 7, (1e5,1e6] 18, (1e6,1e7] 47,
  (1e7,1e8] 106 at 10117159. No n > 359 with count 1, and no zero up to 10^8 (x^9) or 10^7 (x^6).
  The margin grows like n^(1/3). Note: the formalized representationCount restricts x to {0,1,2},
  so it matches the OEIS count only for n < 3^9. That is a strengthening, still true numerically.
- Skipped: oeis-a227156 (needs exact A008407 values for all k, not computable at scale);
  a160325/a160326/a267861/a210531 (counts grow polynomially, no thin margin); the iteration
  conjectures in oe24/oe26/oe27 (a counterexample needs non-termination, not a finite witness).

## Pre-merge snipe ids from thread3d PRs #243890 / #243910 (05:35 UTC): nothing staged
- oeis-a019952 (#243910): FALSE AS WRITTEN, but a FORMALIZATION-GAP. The statement requires
  a 1 = 8, b 1 = 7 and a n + b n = digit n for n >= 1, where digit n is a single decimal digit
  (at most 9), while 8 + 7 = 15. A disproof needs only that (floor(...) % 10 < 10). NOT built:
  it exploits a slip in the formalization, so it needs the user's OK.
- mo-377534 (#243910): irrationality of zeta(3/2), an open problem. Skip.
- mo-426472 (#243910): RH + Goldbach => density-one log^(2+eps) radius bound, research. Skip.
- arxiv-2512.21154 (#243910): tropical Holder means over the space of lattices, research analysis. Skip.
- arxiv-2412.10214 (#243890): the four equidistribution statements are the paper's main bijective
  theorem (mirror symmetry alone does not give them). Over 1 h. Skip.
- mo-390057 (#243890): needs a nontrivial complete Boolean algebra, not of the form P(P(Y)),
  with a complete-lattice-free generating set (with X empty this already needs a rigid
  complete BA with no nontrivial complete endomorphism). Research. Skip.
- mo-410198 (#243890): a separately-affine map R^n -> R^m (m < n) that is not locally open at a
  point whose image is interior to the range. Unanswered on MathOverflow. Natural attempts like
  (x, xy) fail because f(x) lies on the frontier of the range. Research. Skip.

## arxiv-2412.10214 attempt (05:45-06:00 UTC, stopped at the checkpoint)
- Brute-forced the formalized Words for n = 0..6 (counts 1, 2, 6, 24, 120, 720, 5040, so the
  encoding is a bijection with permutations). All four equidistributions hold for these n,
  so the statement is not degenerate and is likely true.
- Looked for a cheap proof. The left-right mirror only gives (p,q,r,s) -> (s,r,q,p). The needed
  swaps (r <-> s fixing q, p <-> q fixing s, etc.) are NOT realized by a right-side-only
  involution: (r,s) is not symmetric after conditioning on the full left data (fails from n = 3).
  So a proof needs the paper's global bijection or generating-function argument on this custom
  encoding, far over the 2 h box. Not built; no lease taken.
- If someone resumes: the Python enumerator (DFS over letters, chaining
  lb(i+1)+rb(i+1)+1 = la(i)+ra(i)+[i<first]+[i<last]) reproduces (n+1)! words. The first step
  would be an explicit bijection to permutations and mapping the four statistics to the 13-2,
  31-2, 2-13 and 2-31 adjacency counts of the paper.

## Ids taken over from h11 (06:05 UTC): nothing buildable
- mo-362487, mo-178695, mo-181336, mo-381139, mo-386516: already judged research above. Skip.
- mo-370703 (#228955): recursive closure of reversible register permutations; a zero-test
  construction plus impossibility for isometries. Research. Skip.
- mo-418244 (#228955): plane topology of dense injective rays (indecomposability). Research. Skip.
- mo-425441 (#228955): a log-truncated bilinear BV/L-infinity harmonic-analysis estimate. Research. Skip.
- mo-431089 (#228955): L^2 boundedness of a twisted convolution with Tricomi U kernels. Research. Skip.
- mo-160695 (#225914): point counts of spaces of rational maps to Fermat hypersurfaces over
  finite fields, recursion plus a failed-asymptotic disproof. Research, far over 1 h. Skip.
- mo-172670: PROVED and staged in pairs/mo-172670 (check.sh accepted). Feasibility was 9; no blocker.
- arxiv-2606.26440: research (asymptotic of prime-indexed Gauss sums over F_q[x]). Feasibility 0;
  blocker: needs the paper's analytic number theory over function fields.
- mo-513379: research (an asymptotic count of roots of (P(P(z))-z)/(P(z)-z) in the disk, with a
  separation bound). Feasibility 0; blocker: an explicit polynomial family plus root localization.
- mo-437309: research (a heuristic limit for the average longest run of Legendre symbols).
  Feasibility 0; blocker: open analytic number theory.
- mo-265169: research (characterizing the genus-2 surface group by subgroup ranks). Feasibility 0.
  The trivial group, free groups and Z^4 all violate the rank hypothesis, so there is no
  small-case disproof; blocker: geometric group theory.

## Prebuild list, old statement PRs (04:40-05:30 UTC)
- arxiv-2610.19585 (#127947): PROVED, staged (numeric sqrt bounds; check.sh accepted). Feasibility 10.
- arxiv-1812.02032 (#124640): PROVED, staged (base-q Lucas reduction; check.sh accepted). Feasibility 8.
- arxiv-2611.33540 (#100938), arxiv-2608.28782 (#110496), mo-374643 (#114245), mo-264018 (#147095):
  those PR numbers are PROOF PRs (files proofs/<id>.lean only), not statement PRs. Not read, skipped.
- arxiv-2406.14032 (#111927): the PR has no file changes. Skipped.
- mo-172315 (#148795): Gaussian small-ball box/ball optimization. Research, feasibility 1.
- mo-428504 (#155615): matching-polynomial trade existence. Research, feasibility 1.
- mo-344747 (#158998): classification of primary ideals in monogenic orders. Research, feasibility 1.
- mo-124326 (#161815): representation-theory statement about 2-transitive suborbits. Research, feasibility 2.

## On-main pool of 45 ids (05:40 UTC): none feasible in ~30 min, no desk calls
Triaged every statement text locally on main (no lease taken, to spare the shared lease cap):
- Open / research number theory: mo-350730 (Fibonacci/Lucas primitive roots), mo-104444, mo-59485
  (Roth-type), mo-170350, mse-1416221, mse-1402023 (odd-perfect-flavoured), mo-461354,
  mo-311650 (RH equivalence), mo-358006, mo-347272, mo-23163, arxiv-2606.03627.
- Analysis / operator theory: mo-500661, mo-513812, mo-242599, arxiv-2312.06076, mo-225395,
  arxiv-2605.05557, mo-499720.
- Algebra / categories / logic: mo-243922, mo-295062, mo-483011, mo-467292, mo-244099, mo-219064,
  mo-334931, mo-359038, mo-394095, mo-313327, arxiv-2301.09804, mo-489897.
- Combinatorics / graphs: mo-455518 (Sperner property), arxiv-2403.19573, arxiv-2206.06942,
  mo-88864, arxiv-2211.14482, arxiv-2101.01100, mo-325358, mo-495426, arxiv-2606.30287,
  mo-479342 (coefficient positivity).
- Topology: mo-393559, mo-506354 (MA + aleph_1-dense sets).
- The two closest: mo-511750 (needs non-periodicity of the iterated det-sequence map; the 0th term
  is invariant, so constant sequences are fixed points, but no elementary bad sequence was found)
  and mo-369515 (M_n = C^{(x)n} + (C^T)^{(x)n} has n+1 distinct irreducible charpoly factors; needs
  the spectral decomposition). Both are over 30 min.

## Prebuild list 05:24 (rival statement-only PRs): nothing staged, no leases
- oeis-a345255 (#184122): optimality of the Carter-Reyes hat strategy over all measurable
  strategies, open. Feasibility 0.
- oeis-a171889 (#187139): van Eck mean-gap ~ log10 n asymptotic, open. Feasibility 0.
- mo-262957 (#187985): part 1 (Small c.E) is provable (target open in the quadrant contains an
  E-ball, so #E <= #X), but part 2 (a unique maximal atlas) needs transitivity of the
  nonstandard corner compatibility. Several hours, and it may fail for this definition.
  Feasibility 2.
- oeis-a273756 (#188777): prime-producing quadratics of every length, Dickson-type, open.
  Feasibility 0.
- mo-396712 (#193589): a ZK / P-vs-NP style statement over a custom machine model. Research.
  Feasibility 0.

## Counterexample hunt list (11 ids), 06:30 UTC: no hits, nothing staged
- mo-28358: PROVABLE (mod 2 the matrix is 1 + J, so det = 1 + n = 1 for even n), but the desk says
  proof_pending (rival #240516). Skip.
- mo-498971 (Wagstaff criterion): no mismatch for any prime p < 1200 (Chebyshev doubling mod W).
  A Lean disproof would need a huge-index T_n(3) anyway. Skip.
- mo-275852 (E: y^2 = x^3 - x, p = a^2 + 1 = 1 mod 8): #E(F_p) = a^2 for every such p up to 24337
  (12 primes), consistent with (Z/a)^2. The general group-structure proof is infeasible in Lean. Skip.
- mo-491521 (constant y maximizes the jump-bounded Hamming ball): exhaustive for n <= 12, all
  k <= n-1 and 2d < n, no counterexample. A general proof is research. Skip.
- mo-330350: the Erdos-Faber-Lovasz conjecture in full (only known for large k). Skip.
- mo-472452: an existential over primes with small multiplicative order, open (no finite witness). Skip.
- mo-447183: a disproof needs infinitely many simple groups, so no finite witness. Open. Skip.
- arxiv-2311.15334: independent-set counts of trees cover all large m. Research. Skip.
- arxiv-2509.22648: LR-coefficient log-concavity along rays, a universal statement. Research. Skip.
- mo-185143 (a model of a weak set theory), mo-428659 (invariant subspaces of X_k): research. Skip.
No leases held.

## AndrewG179 slice (1 Dec statement-only PRs, statements NOT on main; main's 06:10 UTC assignment)
All staged files passed official lint, check.sh (accepted; axioms <= propext, Classical.choice, Quot.sound)
and overlap_check (OK). There are no rival proof PRs: each id's title search shows only the statement PR.
Each proof PR must wait for its statement PR to merge, since one filed before that fails CI.
- mo-429060 (#170756): PROOF staged. dual = primal topology (finite closed cover of each simplex).
- mo-424346 (#170733): PROOF staged. Sierpinski-topos internal logic, all clauses.
- mo-422308 (#170727): PROOF staged. FPDim 2+phi forces rank <= 3, and rank 3 cannot be non-simple.
- mo-417259 (#170684), mo-414822 (#170678), mo-409925 (#170658): the PRs have no statement file
  (empty diff). Skip.
- mo-401917 (#170586): PROOF staged. Symbol-estimate equivalence (C' = sum C_i; T = e_i).
- mo-394958 (#170568): PROOF staged. b = t (v u)^-1 in the central ker p.
- mo-392511 (#170560): DISPROOF staged. Genuine counterexample, P_t with t = s i.
- mo-389628 (#170557): PROOF staged. Strict 2-adjunction built from the inverses of pre/post.
- mo-384866 (#170555): DISPROOF staged. Genuine: a(z) = z, sqrt monodromy -1. The Hodge hypothesis is vacuous.
- mo-380203 (#170540): PROOF staged. Chevalley word/contract identity.
- mo-379144 (#170539): PROOF staged. Weighted Euler trace.
- mo-378576 (#170537): PROOF staged. Properness plus eps = 1/(1+x^2) forces f = 0, not orbit-Morse.
- mo-283398 (#170535): PROOF staged. Blow-up charts via expand-2 factorization.
- mo-375377 (#170527): PROOF staged. Note: an early rival #230182 (Volkopat) exists; main to check.
- mo-364575 (#170488): PROOF staged. f = 0 witness: the lax Lan exists, no strong one.
- mo-361175 (#170478): PROOF staged. Tensor-train contraction by induction.

## ag_slice_h7.txt, h3 share (even lines from 4, worked bottom-up; main 06:40/06:45 UTC)
All staged files passed lint, check.sh (accepted) and overlap_check (OK). At staging, each title search
showed only the AndrewG179 statement PR (no rival proofs). Proof PRs must wait for the statements to merge.
- mo-86419 (#165436): PROOF. Evaluation map from Sym(V*) (x) W via SymmetricAlgebra.lift.
- mo-36576 (#165782): PROOF. Simplexwise covering iff the vertex test.
- mo-448365 (#165979): DISPROOF (refutation signalled by the docstring). J = top, U = empty, f = const 0 on N.
- mo-471372 (#167647): PROOF. The alternating square as cokernel of (1+beta)/2 is functorial.
- mo-447876 (#167713): PROOF. All 7 theta symmetries as Z^4 reindexings (Equiv.tsum_eq).
- mo-247897 (#167819): PROOF. Bounds, plus an explicit 5-point ultrametric where greedy misses the max-MST set.
- mo-60979 (#167914): PROOF. Invariants are functions on the orbit quotient; j is invariant.
- mo-289470 (#167984): NOT DONE. The graded Leibniz rule for the recursive Koszul formula is a heavy
  general proof (the p=q=0 case was checked by hand).
- mo-22335 (#168026): NOT DONE. Probably false (Frobenius on A^1 in char p is flat, surjective and
  injective on points, yet id does not factor through it), but the scheme-theoretic Lean proof is heavy.
- mo-169010 (#168134): PROOF. No universally optimal randomized policy.
- mo-198314 (#168235): PROOF. Stationary density of the two-component kernel.
- mo-313840 (#168410): DISPROOF. Corner compatibility: at x=1, t=0 the PDE forces U(0)=0; U = 1 refutes.
- mo-372870 (#168442): NOT DONE. Unique continuation for minimal graphs needs real-analytic theory.
- mo-59245 (#169092): PROOF. Slash invariance via the coset decomposition.
- mo-263496 (#169248): NOT DONE. Levy-process exit points (research-level probability).
- mo-363030 (#169376): PROOF. Triangle-inequality bound for associated Legendre functions.
- mo-51393 (#169520): NOT DONE. Part 2 needs a CoH comultiplication on F2 with no inverse; unclear
  whether it is even true.
- mo-141866 (#169702): PROOF. Picard/Banach fixed point, with causality via stopped paths.
- mo-221551 (#169962): PROOF. K3 with the Z x S3 action (all clauses).
