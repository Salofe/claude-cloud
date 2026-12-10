CHOSEN IDS: none (03:50 UTC). The desk-free arxiv statements I triaged are open problems, and the provable ones are already taken (see last section).
# Helper h2 status (slice 748..1207 of lefttosolve/push/candidates_all.json)

Checked 10 Dec 00:40 UTC.

* Slice is exhausted: 459 of 460 ids are already solved according to https://lefttosolve.com/api/solved
  (22 MB, one request; 2575 of the 2597 ids in candidates_all.json are solved overall).
* The one left in this slice, oeis-a221471 (n^2 = difference of two Lucas numbers), already has a merged
  statement, an open batch PR #191456 (PythonProgrammer77) and an open reduction #154934. Not attempted.
* Whole site: of 18435 OEIS problems only 152 have no statement upstream; about 6110 are stated and not in
  /api/solved. But the merger backlog hides valid rival PRs: examples found
  - oeis-a121255: three open proof PRs (#140331, #164686, #195174); #140331 passes our checker.
  - oeis-a221834: the stated conjecture is false at n = 8 (a(9) = 111, frozenCount 8 = 110); two open
    disproof PRs already (#157068, #229186). Ours compiled too but was not kept (duplicate).
* Lesson: /api/problems listing fields solved/pending are stale; use /api/solved plus a title search of
  open PRs before any work.

## Update 01:55 UTC (h2 stops here)

* No pair produced: nothing in the slice is open, and no uncontested, provable OEIS target was found elsewhere.
* Of 18435 OEIS problems, 152 have no merged statement. `h2_unstated_open_prs.json` lists, for each of them, the
  PRs whose title contains the id (number, state, title, author, created). Most have a pending statement PR
  from another account (possible snipe pool once those statements merge), and several already have proofs
  filed against those pending statements (e.g. oeis-a131649: statement #110247, proof #111193).
* A rival-PR title search over 265 of the stated-but-unsolved ids: 264 already have proof PRs.
* Ideas checked and dropped (with reason):
  - oeis-a394752 (octal game .404, last P-position 286): Grundy values keep growing (max 210 by n = 6000),
    so it is not periodic and the Guy-Smith periodicity theorem cannot give a finite proof.
  - oeis-a073117 (b(n+1) = b(n) + b(n) mod (n+a) eventually arithmetic): true on a in 0..59, b1 in -200..399,
    but transients run up to about 300k steps (a = 24, b1 = -197, slope 73191): open dynamics, no finite proof.
  - oeis-a103990 pending statement #102323: a nested rational recursion; heavy and unmerged.

## Update 00:55 UTC: new slices (candidates_v2 58..85, candidates_v2b 34..67)

* candidates_v2 58..85: 21 of 28 in /api/solved. The other 7 (a322043, a322051, a221471, a286429, a286430,
  a267297, a070931) all have a merged statement upstream (statements/<id>.lean on upstream main, 9 Dec 23:52)
  and open or closed rival PRs (a286429 #131477 and a286430 #166679 are open proof PRs).
* candidates_v2b 34..67: 7 solved; all 27 others already have a merged statement (mostly Sun four-square
  representation conjectures, plus a296179, a082447, a231366, a129817, a139772, a235703, a261878, a262136,
  a397153).
* So no pair can be made from either slice. Tip: test `statements/<id>.lean` in a fresh upstream clone; it is
  faster and more reliable than the site API for the has-statement check.

## Update 01:35 UTC: MathOverflow slice (mo_free.json idx 300..599)

* 300 ids; 1 already has proofs/<id>.lean on main. `h2_mo_slice_prs.json` maps the other ids to the PRs whose
  title names them; 28 of these are also listed in content/open_review.json (statement under review). 101 ids
  have at least one OPEN PR, and the elementary ones are all taken by valid rival proofs:
  - mo-114290 (periodic set without 3-APs of step r): rival #122307 (29 Nov) passes our checker.
  - mo-438697 (sum 1/(n^2+1) = (pi coth pi - 1)/2): rivals #239034, #239126, #239471 all pass our checker.
  - mo-71234 and mo-172837 (trivial identities): the desk answers 409 statement_under_review (flagged
    trivial); several rival PRs anyway.
* The remaining 170 ids with no open PR are research-level or open (Sun-type representation conjectures,
  topology, category theory, analysis). Numeric screens found no counterexample for mo-181683 (r < 4000),
  mo-196609 (all < 3000), mo-258197 (n < 20000), mo-443850 (p < 3000), mo-135608 (n < 100000); no witness
  found for mo-406938 (a, b, c < 40), mo-415350 (x < 40000), mo-450483 (weighted search), mo-450685 (< 3000).
* Formalization-quirk disproof (NOT filed, needs the user's approval): mo-444233 is false at a = q = 1
  (and a = 1, q = 2): |2u| < q and |2v| < a force u = v = 0, so a*u + q*v = 0 != 1. It already has open PRs
  (#121346 and later).

## Update 02:10 UTC: desk-filtered pass
* Desk (problem=<id>) on 20 elementary-looking ids with open PRs: 11 proof_pending, 2 reported_solved_elsewhere,
  7 too_many_leases (the account-wide limit of 10 leases is used up by other helpers, so the desk cannot screen
  them). For those 7 I checked the rival proofs directly: mo-247354 #193917, mo-376929 #192549, mo-89880 #184506
  and mo-165093 #154861 all pass our checker. mo-198749 (no alternating quotient of (2,3,7;10) up to degree
  126) and mo-253180 (independent sets of size k in groups of order O(k^2)) have dead rival PRs but are
  research-level.

## Update 02:25 UTC: mo_unformalized_answered.json idx 200..399 (statement + proof pairs)
* Triaged all 200 titles and tags. Almost all are research-level (automorphic forms, Iwasawa theory,
  forcing/large cardinals, SPDE, motives) or soft or reference requests; none has a complete answer that could
  be formalized in about an hour.
* Read the question and top answer for the 12 that looked most elementary: mo-315780, mo-165204, mo-392985,
  mo-392723, mo-41725, mo-302342, mo-209824, mo-153813, mo-484780, mo-176580, mo-153994, mo-275935. All have only
  partial, heuristic, algorithmic or reference answers (e.g. mo-209824 answer: alpha near 2 "for many shapes";
  mo-392723: an analytic winding-number proof over Haar measure, far from an hour of Lean).
* No pair produced; no lease was taken (the slice never reached the desk-probe step).

## Update 02:45 UTC: snipe assignment (snipe_assign.json key h2)
| id | statement PR | result |
|---|---|---|
| mo-381751 | #149536 | skip: asks for a computable f with polynomial bound on the least grid size of good point sets (crossing polygons, face 2-colorings, equal-area test): research-level |
| mo-191539 | #147265 | skip: PR head ref no longer exists (pull/147265/head not found), so the statement cannot be fetched |
| mo-494933 | #146340 | skip: needs Computable₂ of an enumeration of totally balanced hypergraphs; provable in principle, but a Primrec proof of the SpecialCycle test is several hours of work, and the statement trivializes the MO question (likely flagged) |
| mo-381990 | #121746 | skip: open rival proof PRs #121775 and #239522 |
| mo-83962 | #106702 | skip: open rival proof PRs #106710 and #226114 |
| oeis-a342559 | #181666 | skip: open PR #150395 with the same title; also spherical-code optimality for 48 < n <= 120 (open) |
| oeis-a379732 | #181666 | skip: densest packing of truncated tetrahedra = 207/208 (open), and rival PRs #112706, #200286 |
| oeis-a399147 | #181666 | skip: no three sides of polygons P3..Pn concurrent, plus an exact crossing count, for all n: research-level; rival PR #115106 |
| oeis-a399821 | #181666 | skip: infinitely many maximal prime clusters (Hardy-Littlewood type, open) |

## Update 02:20 UTC: snipe batch from rival statement PR #221011
No open PR titled with any of these ids; all skipped as research-level (no hour-sized proof):
| id | content |
|---|---|
| mo-287711 | minimum character of sequential non-Frechet-Urysohn spaces equals a (compact case) and b: cardinal characteristics, research-level |
| mo-294676 | union of a continuous chain of sigma-centered complete suborders is sigma-centered: forcing, open |
| mo-323306 | Carnot groups with Carnot-Caratheodory distance (statement cut off at 45 lines): sub-Riemannian geometry, research-level |
| mo-331892 | Maass cusp form eigenvalues lie in the field of Kontsevich-Zagier periods: open |
| mo-374627 | SC property of C*-algebra spatial tensor products: research-level |
| mo-456572 | computable presentations / effective model theory statement: research-level |
| mo-457452 | Cheeger constant of metric 2-spheres <= 2 sqrt(pi/Area) under equal-area minimizer hypothesis: open conjecture |
| mo-473127 | regularity of weak solutions of divergence-form elliptic equations, d > 2: research-level |

## Update 02:35 UTC: Erdős variants (all tagged `category research open` at the pinned commit)
| id | result |
|---|---|
| Erdos649.tong_question | skip: Tong's question (for each odd prime q, infinitely many p with no n having P(n)=p, P(n+1)=q) is open; Tong's quadratic-residue argument only works with p and q swapped |
| Erdos733.limit_exists | skip: existence of lim log f(n)/sqrt(n) for line-incidence sequences is open (only Szemeredi-Trotter bounds known) |
| Erdos977.factorial | skip: P(n!+1)/n -> infinity is open (known only under abc, Murty-Wong; best unconditional Lai's limsup >= 7.24) |
| Erdos1050.transcendental | skip: transcendence of sum 1/(2^n+t) is open (only Borwein's irrationality) |
| Erdos1044.fixed_degree | skip: Tang's conjecture that z^n - 1 minimizes the boundary length for every fixed degree n is open (proved only for n <= 2, which is the separate variant fixed_degree_of_le_two) |
No leases taken.

## Update 02:55 UTC: snipe batch #243093 / #243206 / #243207
| id | result |
|---|---|
| oeis-a165686 (#243207) | provable (identity checked to 60 terms; plan: expand the denominator, omega on the floor-division quasi-polynomial for n >= 19), but rival PROOF PRs #243168 (vadimloginov) and #243171 (Masquer) already contain proofs/oeis-a165686.lean: skipped |
| mo-373039 (#243207) | rival PRs #243162, #243173, #243191 titled with the id: skipped (it would be provable: a non-free invertible ideal of Z[sqrt(-5)]) |
| mo-361304 (#243207) | rival PR #243188: skipped (2D fundamental solution of the Laplacian; polar coordinates + Green, hours) |
| mo-450034 (#243207) | rival PRs #243170, #243180, #243192: skipped |
| mo-337777 (#243206) | rival PRs #105469, #243116: skipped (inertia groups of an Artin-Schreier-type extension, research-level) |
| mo-112471 (#243093) | rival PR #243066: skipped (Hilbert schemes, research-level) |
| mo-176517 (#243093) | rival PRs #243061, #243077: skipped (simplicial homotopy colimits) |
| mo-204690 (#243093) | rival PR #243086: skipped (homotopy colimits in model categories) |
| mo-242599 (#243093) | rival PR #243074: skipped (strictly singular operators on Lp, C[0,1]) |
| mo-261680 (#243093) | rival PRs #243062, #243070: skipped (Galois cohomology of the cyclotomic tower) |
| mo-457111 (#243093) | no rival PR; skipped: three claims on L2 operator norms (n/2 bound for every Hermitian matrix, an exact value for J - I, and equality with half the spectral spread under transitive symmetry) need eigenvalue and operator-norm machinery, well over the 1.5 h limit |

## Update 03:50 UTC: harder on-main targets (arxiv-* with no proof on main)
* 675 arxiv-* statements on main have no proofs/<id>.lean. A desk scan of the first 61 (stopped, because it
  ties up the shared lease cap): 49 FREE, 6 proof_pending, 6 reported_solved_elsewhere. FREE essentially means
  open: e.g. arxiv-1807.00908 (Barina's 7x±1 conjecture; checked all n < 300000 reach 1), arxiv-1801.04770
  ((a^n-2)(b^n-2) = x^2 forces n <= 6; no solution with a, b < 400 for 7 <= n <= 39), arxiv-1809.08324
  (Seymour-Spirkl Conjecture 1.5, implies Caccetta-Haggkvist), arxiv-1804.06328, 1806.07720 and 1807.04826
  (research).
* The provable known results among them are all taken by rival PRs filed in the last day (bigdegenenergy,
  Interne52105110, xor2k, vadimloginov, evnsnclr). Desk: proof_pending for arxiv-2401.00066 (Stirling/rising
  factorial), arxiv-2504.09429, arxiv-2507.08970 and arxiv-2307.03037; reported_solved_elsewhere for
  arxiv-2309.13370 and arxiv-2006.10209; statement_under_review for arxiv-2109.07985; proof_pending for
  arxiv-2106.11568.
* No lease held; no attack started, so nothing to resume.

## Update 04:20 UTC: arxiv batch1 (67 ids, all read)
* Provable as written: arxiv-2606.15086 (telescoping ledger inequality). Desk: proof_pending, which is OUR OWN
  PR #242890 (plus rival #242800 bigdegenenergy): nothing to do.
* Checked and dropped:
  - arxiv-2603.17434 (|{a<n : n | a^2-1, a | n^2-1}| <= 3): true for all n < 200000 (544 n with exactly 3).
    By Vieta jumping, an | a^2+n^2-1 gives x^2 - kxy + y^2 = 1, so A(n) = {1, n-1} plus the pairs of
    consecutive terms of U(k): 0, 1, k, k^2-1, ... ending in n. The bound says n is at most one value U_m(k)
    with m >= 3, k >= 3: a Bilu-Tichy-type equal-values problem, open. The desk lease was taken and released.
  - arxiv-2602.08286 (Sun's x^2+ny^2 conjecture), arxiv-2307.09736 (symmetric bracket-Hadamard matrices of all
    orders), arxiv-2604.17847 (Fibonacci totient converse), arxiv-2609.28509 (rank-two Nahm-sum identity, a
    conjecture): open.
  - The other 59 are research-level analysis, topology, PDE, probability, algebraic geometry or asymptotic
    statements, and no finite or kernel-checkable range was found.
* Formalization gaps / trivially true as formalized: none spotted in this batch.

## Update 04:40 UTC: OEIS batches oe15, oe16, oe17 (210 ids, all skimmed)
* No genuine provable-as-written target and no counterexample found; nothing built.
* Trivially true as formalized (NOT built; for the user's decision, likely to be flagged trivial):
  - oeis-a350417: `a` is a hard-coded list of the OEIS data and main checks a 1..a 5 against it (decide).
  - oeis-a346071: main is just the three scaled cube identities 54^3 = 45^3+36^3+27^3 = 48^3+36^3+6^3 =
    53^3+19^3+12^3 (times t^3) plus inequalities, provable by ring/omega; it states none of the sequence's
    minimality content.
* Formalization gaps spotted: none.
* Dropped after reading the definitions: oeis-a333886 (Burnside count of 4x4 symmetric matrices up to row/column
  permutation: needs a full orbit-counting proof), oeis-a343784 (transcendence of sum lambda-parity/2^k: open),
  oeis-a354775 and oeis-a355896 (long-range structure of greedy Two-Up type sequences). The rest are
  permutation/surjectivity claims about lexicographically-earliest sequences, finiteness claims about
  representation exceptions, or Sun-type conjectures: open or research-level.

## OEIS batches oe18-oe23 (420 statements, read docstring + main; 04:xx UTC)
Nothing provable-as-written and non-trivial; no leases taken, no pairs staged.
- oe18-oe20: greedy-permutation conjectures, Somu-Tran exception bounds, Sun-type conjectures, Collatz variants: all open/infinite.
  oeis-a381678 (Nat.find over all k, nonexistence claims): infinite, open. oeis-a394750: limits, skip.
  oeis-a380455 (polyomino factorisation, area 14-17): finite but far beyond kernel budget. oeis-a392241: ~1e9 greedy steps, infeasible.
- oe21-oe23: classic open problems (Collatz, Legendre, Brocard, Goldbach, Pillai zeros, Erdos-Straus, Lehmer/Carmichael,
  Pegg n^3-n=k!, Gilbreath, aliquot), records needing open optimal packings (a084644), finite-looking claims that
  quantify over all n (a065712/a065714 digit counts of 2^n, a056888 finiteness, a069586/a075788-91 zero lists,
  a066426/a066435, a072808, a080070, a086469). a065069 needs squarefreeness of Fib(k) for k up to ~10^4: infeasible.
  a016069, a039824, a062730 (n>=N closed forms over Nat.nth / coefficient sets): open as stated.
- TRIVIAL as formalized (user decision, not built):
  - oeis-a382121: `a` is a hard-coded list; main checks the first 8 values against that list (decide/rfl).
  - oeis-a006415: `a n` is DEFINED as the binomial formula and main restates it verbatim (`fun n => rfl`);
    the real content (it counts the OEIS objects) is not formalized.

## Deep-formalization arXiv batch (03:3x UTC)
Desk: 1801.08071, 1901.03787, 1902.01291, 2003.03889, 2106.11568 = proof_pending; 1812.06586, 2006.10209,
2101.01100 = reported_solved_elsewhere. Only arxiv-2006.10183 was free: it asks for finite limits of
(log n!/2 - log maxdim)/sqrt n for Young AND strict (Schur) diagrams. Ordinary half = Aggarwal-Elboim 2026
(deep), strict half open. Not feasible; lease released (too_hard). Nothing built.

## Closable reductions slice0 lines 1-20 (04:0x UTC)
No tree closable by us; nothing staged.
- mo-181683.R2: H2 proof_pending; H1 (finite, h<=2048) has rival PR #190196 (Atlas-did, filed 4 Dec, still "sent").
  Our checker ACCEPTS #190196 (kernel ok, lean 520 s), so the tree is already closable by others. Our own H1 draft
  (divisor-pair kernel checker, 32 chunks) kept in scratch only; lease released.
- Open-in-disguise (steps proved equivalent to the root by a converse in the reduction): oeis-a367646.R1, oeis-a256587.R1.
- oeis-a391120.R2.H1: false-looking window: a=2,b=1,e=1,d>=11 gives no 9 in the low d+1 digits, so it hinges on the
  free high digits r = the open conjecture. Same for H2.
- Infeasible/open: a076438.R1.H3 (Pillai, unbounded q; H1/H2/H4 not_found_or_solved), kissing 5/6/7 (open),
  multiplicative persistence, A4290 (9k-digit bound = open), a023108 (196), Erdos128, 1-factorization, Green39,
  elliptic rank <=31, a127208.R2.H1 (Baker-type; H2 pending), a082613, a033919 (dual Sierpinski, huge primes),
  mse-1803721.H2 (unbounded), arxiv-2610.21210 (planar hypohamiltonian <34 search), Erdos647.R4.H2/A262403 (not open).

## Fresh-merge pool (04:10 UTC), ids mo-509304 arxiv-1806.10184 oeis-a340497 mo-352236 mo-184814
- mo-509304: skip, feas 0. Irrationality of the Apollonian gasket dimension, open.
- arxiv-1806.10184: skip, feas 0. Hausdorff dim of the mean-median limit graph > 1; the limit function's existence/regularity is itself conjectural.
- oeis-a340497: skip deep attempt, feas 2. Sigrist-Sloane conjectured g.f. (2021, open). C simulation of A340488 to 1.5e10 terms:
  formula matches every n <= 81919 (b-file stops at 4095), no disproof. Proof needs the full block structure of the XOR-count sequence over a List-based def.
- mo-352236: skip, feas 0. Uniform measure maximises the expected triangle area on S^2, research-level, no Mathlib sphere-integral toolkit.
- mo-184814: skip, feas 1. True via Yang/Bourgin Borsuk-Ulam for free involutions; Mathlib has no Borsuk-Ulam at all (only n=1 is IVT-level).
No leases taken. Nothing staged.
- arxiv-2501.12055 (#109942, max-otc): PROVED, staged pairs/arxiv-2501.12055 (check accepted 17 s), feas 7. Risk: author's own open PR #109985 under the same title.
- mo-106922 (#161448, futurum-dev): PROVED, staged pairs/mo-106922 (Gamma = 1), feas 10.
- mo-422613 (#97257 max-otc; competing statement #226610 Volkopat): PROVED for both statement texts, staged pairs/mo-422613, feas 8.
- mo-204074 (#158277 ruben-deev): PROVED, staged pairs/mo-204074, feas 7. Proof does not fit the competing statement #158568 (Gram form, would need isometry extension; not built).
- mo-309906 (#111576 Trlstanc): PROVED, staged pairs/mo-309906, feas was 4. Rival proof PR #131441 (julianibarz) is currently rejected.

## survexman #244267 list (05:10 UTC)
PR #244267 is a [batch] PR whose head contains main's files: all 10 statements are ALREADY ON MAIN (identical blobs), no proof on main.
Desk: mo-100261, mo-130128, mo-151399, mo-245482, mo-250798, mo-28098, mo-352357, mo-364689, mo-490288 = proof_pending (rival proofs filed).
- mo-426149: free at desk, skip, feas 1: open model-theory question (unstable NSOP theory where invariant types are coheirs); no formalization shortcut found. Lease released.
- mo-204613 (#124492): skip, feas 2-3. Needs the von Neumann lemma (combinatorial row/column transposition argument on arbitrary Young tableaux), multi-hour; rival proof PR #125032 (DanielZagaynov) is rejected but likely re-pushed at the merge.
- mo-235288 (koganei batch #200593): skip, feas 1. Asymptotics of the volume ratio of n points sharing a unit ball as n->inf, uniformly over r(n)->inf, plus C(d)->0: research-level analysis. (The PR's other id, mo-453553, already has a proof on main.)

## Counterexample hunt (05:25-06:00 UTC); all leases released at once, none held
- mo-74632: desk proof_pending, skipped.
- mo-96892: no search (needs Mordell-Weil ranks/generators of specific curves), feas 0.
- mo-423652 (Sun's product congruences, p = 1 mod 8): all four congruences hold for every p < 1200. No counterexample.
- mo-496091 (Kostka-Foulkes monotonicity, exists N0): not refutable by finite search, skipped.
- arxiv-2611.17855: index-one arrays, exact max clique: n=3:2, n=4:3, n=5:5, n=6:10 (bounds 4,6,8,11), no violation; n=7 run did not finish.
  Payne part: GF(2) signing system: s=2,3 signable; s=4 (11,5,2) and s=5 (Z2^4, Z4^2 (16,6,2) biplanes) unsignable, consistent with the conjecture.
- mse-4941096 (digraph on Z, first = second out-degree, strongly connected, bounded arcs): exhaustive periodic search, arcs <= 2 with period <= 8, arcs <= 3 with period <= 5: no example. Statement (no such graph) untouched.
- arxiv-2603.05100 (no minimally tough non-complete chordal graph with t > 1): all connected chordal graphs (perfect elimination generation) n <= 9: none (n=9: 29.0M generated, 681,738 with toughness > 1, none minimally tough).
- arxiv-2503.01665 (generic volume rigidity rank via sSup/fderiv), arxiv-2610.37207 (quiver counting polynomial vs Lie algebra), mo-112527 (computability), mo-242067 (RSK uniqueness over all bijections): not testable in time, skipped.
Nothing staged.

## Old unmerged statement PRs (05:35 UTC; all 20 desk-free, leases released at once; none on main)
All skipped, nothing staged. Feasibility 0-1 each:
- mo-286086 (#235109) derived-category 3x3 lemma with homology exactness: 1 (needs octahedral/9-lemma machinery).
- oeis-a393840 (#188914) Fermat-factor conjecture: part 2 quantifies over all n (open), 0.
- mo-284091 (#188416) class-group fourth-power asymptotics: 0.
- mo-238324 (#186567) Banach-space bidual approximation iff: 0-1.
- mo-400861 (#186567) expected support of optimal strategies, random matrices: 0.
- mo-280351, mo-313007, mo-468966 (#185416) representation theory of algebras (Ext, Nakayama, UT_n counting): 0.
- arxiv-2110.01055, mo-120452, mo-217529, mo-289073, mo-326169, mo-346563, mo-379199, mo-412200, mo-476554, mo-496290, mo-511383, oeis-a345267 (#184541):
  research-level (partition kernels, quantum groups, Artin-group reduced words needing word-problem proofs, invariant theory, free skew fields,
  convex kissing, group homology of SO(2,1), existence of a Lenz-Barlotti I.6 plane (open), Hopf integrals, Vandiver-type class numbers): 0-1.

## SirMacke/momiji555 statement-only PRs (06:05 UTC; no desk calls; nothing staged)
- mo-278649 (#235697): Poincare series of lattices in SL(2,R), left vs right nonvanishing. Research, feas 0.
- mo-277013 (#235109; an older competing statement PR #185281 by deepqntm also exists): every permutation is the Nakayama permutation of a connected f.d. Hopf algebra. Research, feas 0.
- oeis-a060699 (#228490): a Mills-type constant with exponent 1.221 giving primes for ALL n. Open, feas 0 (finite part checkable but the infinite part is not).
- mo-120967 (#227793): representability of the fppf normal-closure sheaf. Research AG, feas 0.
- mo-111088 (#227427): differentiability of the space-time Brownian exit functional at the center. True via interior regularity of the backward heat equation (n=0 trivially), but no Mathlib support, feas 1.
- arxiv-2610.27967 (#220996): biradial Fourier restriction estimates iff region. Harmonic analysis research, feas 0.
No rival proof PRs found for these ids.

## Window 2026-11-30 00:00-12:00 UTC prebuilds (06:30-07:00 UTC)
Listing: 3,204 open PRs in 24 half-hour windows (some windows hit the search rate limit, so the list is partial); 1,812 single-id titles
by other authors not in exclude_ids.txt (1,706 ids). Statement-only (adds statements/ID.lean, no proofs/ID.lean, not on main, not flagged,
no proof PR in the window): 52 candidates. Rated 7+: 11. All 11 staged, each accepted by check.sh against the rival's exact file, overlap OK:
- arxiv-1912.05363 (#149418) eb26244 | arxiv-2302.10044 (#149649) c361f38 | arxiv-2407.09881 (#150508) 7d4b928
- arxiv-2006.03013 (#149047) 12cbd1b | arxiv-1902.06560 (#150737) 58a306f | mo-218258 (#151150) cf4c730
- mo-381633 (#150781) b545c8c | mo-469142 (#151375) a8ebd29 | mo-368287 (#150733) c8a1af9
- mo-208746 (#151939) a800b80 | arxiv-2609.12311 (#150146) b72c7ef
Skipped, rival proof PRs (HomelessNoodles): arxiv-1804.01480, 2306.07039, 2512.02570, 2609.17321, 2103.10117.
Rated below 7 (not built): arxiv-2309.16582 (5, t-structure orthogonality not in Mathlib), mo-501512 (5), mo-129069 (5), mo-173139 (5),
mo-79605 (5), mo-176061 (4), arxiv-1810.01526 (4), arxiv-2108.13566 (4), mo-309644 (4), mo-454973 (3, n=3 part needs all 9! perms),
mo-387430 (3; part 2 numerically true to n=18), mo-275935 (3), mo-254941 (3), mo-390572 (3), mo-462309 (2, Cech H^2 refinement),
mo-215750 (2), oeis-a331020 (1, needs explicit pi(n) bounds), oeis-a219963 (1), the rest (analysis/probability/research) 0-2.

## AndrewG179 1 Dec slice (ag_slice_h5.txt even lines 4..40, bottom-up; 07:00-07:15 UTC)
19 ids, no desk calls, no rival proof PRs found. Staged 13 (all accepted by check.sh against the AG statement files, overlap OK):
- mo-362481 #165775 DISPROOF 5e00f48 | mo-316932 #166282 d0bc9b9 | mo-247474 #167712 b8b4f63 | mo-260730 #167806 71aa841 (main is a negation; proof)
- mo-415175 #167979 0d95e9c (negation; proof) | mo-408947 #168023 DISPROOF d496f8f | mo-160646 #168117 DISPROOF 12bece1
- mo-437816 #168188 d926e70 | mo-365958 #168383 a259ffb | mo-209414 #169091 192ca6f | mo-261512 #169239 DISPROOF 947945f
- mo-338595 #169344 3701d15 | mo-220498 #169956 e2eb7c0
Not staged: mo-195664 #165420 (false ONLY via a formalization gap: m = 1 makes the cell a single point, so p = 2 is impossible; the
docstring does not signal refutation; reported, not staged), mo-182953 #165961 (research), mo-458640 #167905 (PDE uniqueness, research),
mo-416366 #168440 (5: needs a retract-of-dualizable argument not available in the interface), mo-51343 #169518 (4: asymptotic kernel
estimate on an unbounded strip), mo-138698 #169687 (3: continuous logic).
Note: mo-261512 also has a competing STATEMENT PR #181348 (Jingbei-Bai), not a proof.
