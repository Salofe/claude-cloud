# Helper h8 status (10 Dec 2026, ~01:05 UTC)

- Slice 1520..1667 of lefttosolve/push/candidates_all.json: all 148 ids are already SOLVED on the
  site (checked /api/problems/<id> for every id; solvers caa1982, jleguina, justusklocke-cloud, ...).
- Whole candidates_all.json (2,597 ids): only 1 id (oeis-a007780) still lacks statements/<id>.lean on
  upstream main (shallow clone of main at 00:04 UTC). The list is exhausted.
- data/extra2.json: only 170 OEIS rows lack a statement on main; nearly all are open/infeasible
  (Goldbach/Collatz/prime constellations, English number names, Tchuka Ruma sporadic terms, ...).
- Pivot: looking for proof-only targets among the 6,157 OEIS statements on main without
  proofs/<id>.lean (proof-only results go to pairs/<id>/proof.lean with meta.json notes
  "statement on main", to be filed as single-file PRs titled with the id).

## Final (10 Dec, ~01:40 UTC): no pairs produced; nothing feasible left in the pool

- Proof-only scan: 6,157 OEIS statements on upstream main have no proofs/<id>.lean. Filtered for
  counting / g.f. / recurrence / Barker-Hardin types: only A146123 and A146126 remain (n X n arrays of
  squares with every (n-3) X (n-3) [resp. (n-2) X (n-2)] subblock summing to 4 [resp. 5], each entry equal
  to a neighbour; kind open, difficulty 45, no pending proof, othersWorking 0 at 01:20 UTC).
  Brute force (pairs/notes-h8/a146123_bruteforce.py) reproduces a(5..9) = 1, 540, 4120, 12188, 31000;
  entries are 0/1 only (a 4 would need an equal neighbour, so a block sum of 8). But at n = 9 the
  solutions fall into 7,424 distinct one-placement types over the 7 x 7 row/column classes
  (3 top, middle, 3 bottom), so an all-n Lean classification looks like days of work. Lease released (too_hard).
- The rest of the unproved OEIS statements are open problems (Sun-type representation conjectures,
  primes, asymptotics, packings, kissing numbers, Goldbach variants) or huge computations
  (A140454 needs primality tests up to 10^18; A275904 a recurrence of order 6.8 million).
- FORMALIZATION GAPS (trivially provable statements on main; NOT filed, per the standing rule to ask
  the user first, LEARNINGS U4):
  * oeis-a271673: `theorem main : ∀ n : ℕ, 0 ≤ a n` with `a : ℕ → ℕ` (proof: `fun n => Nat.zero_le _`).
  * oeis-a350417: `a` is defined as the literal list of OEIS data, and main is
    `a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 4 ∧ a 4 = 5 ∧ a 5 = 7` (proof: `by decide` or `⟨rfl, rfl, rfl, rfl, rfl⟩`).
  Both are probably flagged or held, since nobody has filed them.
- Suggestion for the main session: helper capacity on OEIS pairs is now idle. The live upstream
  activity (PR numbers around 242,1xx) is in mo-* questions, reduction steps and batch PRs.

## v2/v2b slices (main-session message 00:55 UTC; checked ~02:10 UTC)
Every id in candidates_v2.json 226..251 and candidates_v2b.json 238..271 already has statements/<id>.lean
on upstream main (so these are proof-only targets). 34 of the 60 already have proofs/<id>.lean on main.
The 26 without a proof and why I skipped them:
- 2D cellular automata x-axis (A279143 Rule 137, A279144, A284026, A284027; open, d37, 20 pts, free):
  the Rule-137 state is not eventually periodic. The centre has period 6 only up to L1 radius ~40-60 and
  the nested structure keeps growing, so the x-axis needs a closed form for the whole growing 2D
  pattern. Not doable today; a 2D pattern-closure approach would be a multi-hour research job.
- Open problems: A237588 (sigma(n) = 2n - 1 only for powers of 2), A228947 (s(n) = phi(n) only for
  n = 2), A400802/A401036/A401119 (APN exponents, Dobbertin), A087970 (Collatz maxima), A112695
  (Collatz), A053617/A165545 (non-D-finite), A263613, A075127, A016729, A214294 (packing bound),
  A235112, A239273/A118738 (asymptotics), A215594, A399145, A347943, A022558, A029766.

## MathOverflow slices (main-session messages 01:05 / 01:20 UTC; work 01:05-01:45 UTC)
Slice mo_free idx 2100..2399 (299 ids without proofs on main). Desk probe of every id (each lease released at once):
51+ leaseable, the rest 409 (statement_under_review, proof_pending, reported_solved_elsewhere, already_solved).
- Every elementary-looking statement in the slice (20 checked: mo-331213, mo-130105, mo-220040, mo-182948,
  mo-137659, mo-126852, mo-380192, mo-381308, mo-401078, mo-70548, mo-357963, mo-252390, mo-348907,
  mo-223156, mo-162476, mo-393440, mo-336383, mo-490637, ...) is flagged statement_under_review.
- Leaseable ones are genuine research questions; none has an accepted MO answer. Tried and released:
  mo-511399 (6 square values of (ax+1)(bx+1)(cx+1): open, best known 5), mo-480766 (x^4+y^3+z^2+1=0
  infinitely many: open in Grechuk's book; no integer polynomial family with deg x = 1, deg y = 2 found),
  mo-294527 (heuristic only), mo-212985 (open).
- Second slice idx 1350..1499 (reverse): 127 unflagged ids without proofs, read all statements; all research
  level. mo-337981 (n / Var(divisors n) injective): no collision for m, n <= 200000. mo-308588 (5 products =>
  4 products; Kohl 2018, open): useful lemma found: for x, y with c = [x,y] != 1, the triple (x, y, (yx)^-1)
  has products {1, c, x^-1 c x, (yx)^-1 c (yx)}, so exactly 4 iff c commutes with none of x, y, yx. In random
  S4-S7 samples this triple always works when the coincidence is of the "same middle" type (acb = bca),
  never uniformly for the "cyclic" type (abc = bca); class-2 groups need another argument. Released.
- Desk returned too_many_leases at ~01:25 UTC (the lease cap seems to be shared by all Salofe sessions).

## Whole mo_free list, unflagged elementary-looking ids (leased, searched, released)
Existence questions, searched and released (no witness found):
- mo-406938 a^b+b^c+c^a=d^e (distinct, >1): none with a, b, c < 40.
- mo-415350 x^3+1=(x-k)y^3: none for x < 200000 with x-k < 3000.
- mo-269278 area(x)+area(y)=area(z), x, y, z > 1 rational: exact search over all pairs of primitive
  Pythagorean triples with hypotenuse <= 120000: none (float search gave only false positives).
- mo-514297 x^4+3y^4=z^4+t^4: none with all variables <= 6000 (MO answer: none <= 2500).
- mo-515053 w^5+x^5+y^5+z^5=1 with |wxyz|>1: none with |w|, |x|, |y|, |z| <= 3000.
- mo-508919 (no integer points): no congruence obstruction mod m < 400.
Open conjectures leased and released at once: mo-123918, mo-476578, mo-316208, mo-507809, mo-336352,
mo-337954, mo-151173. Desk said proof_pending for mo-438697, mo-94992, mo-28358, mo-33359, mo-233553,
mo-202933, and statement_under_review for mo-369735.

## mo_unformalized_answered.json slice idx 1000..1199 (main-session message 01:50 UTC)
All 200 entries have easy_tags = 0. The list's 715 easy-tag entries are idx 0..714. This slice is
algebraic geometry, homotopy and category theory, PDE, operator algebras, mathematical physics, and
soft or reference requests. I read the titles and tags of all 200, plus the question and top answer for the
three that looked most concrete: mo-349048 (wrapping three balls: only rough bounds), mo-176033
(literature question), mo-293254 (Berger-sphere distance: the answer gives no formula). No faithful
statement with a complete, Mathlib-formalizable proof. No desk leases taken (the cap is shared).

## Snipe assignment (snipe_assign.json "h8"; main-session message 01:57 UTC). Rival statements read via
## git fetch of pull/<N>/head in my own clone (the REST API for that repo is not enabled for this session).
No open proof PR for any of the six (search: only bigdegenenergy statement PRs). All skipped as infeasible:
- mo-499930 #240069: Lipschitz domain smooth inner approximation (five-part statement with cones, Λ_j homeomorphisms, coordinate cylinders, surface measures). Far beyond 45 min.
- mo-415664 #240064: Littlewood-Richardson coefficients (product rule for Schur polynomials, determinant sum formula, Durfee-square reduction, ...). Several deep parts.
- mo-266461 #240054: Bessel Sturm-Liouville expansions (zeros of J1, ODE eigenfunctions, orthogonality, convergence). Mathlib lacks Bessel theory.
- mo-13538 #240049: Hausdorff-measure realization by a compatible metric (dimension theory). Research-level.
- mo-308218 #239767: #(group structures on X / convergent automorphism towers) = 2^#X. Needs 2^κ pairwise
  non-convergent transfinite automorphism towers (Just-Shelah-Thomas style). Far beyond 45 min.
- mo-90076 #239636: H_2 of free nilpotent p-groups via Witt ranks. Needs group homology computations Mathlib lacks.

## arXiv batch7 (66 merged statements; main-session message 03:15 UTC)
Read all 66 statements; nearly all are open research conjectures (Morley rank, Stokes waves, RH moments,
Turán densities, irrationality of pi's measure and the Gompertz constant, ...).
- arxiv-2008.13423 (#15): PROVABLE AS WRITTEN. It is a semidirect-product normalizer lemma with a 10-line proof
  (B normalizes X = N(H∩A)∩A since B ≤ H; X∩B ⊆ A∩B; N(H) = X ⊔ B via H = (H∩A)B and g = ab).
  Brute force over S3, S4 (two splittings), A4, D4, AGL(1,5) and AGL(1,7) found no counterexample. SKIPPED: the desk says
  proof_pending, and rival proof PRs #240407 (rtflynn) and #112271 (ceejcake) exist.
- No genuine counterexamples found. Checked as possible disproofs and found consistent: #56 arxiv-2606.30287
  (m = 1 case), #14 arxiv-2007.00967 (p not dividing |G|).
- No formalization-gap or trivially-true statements spotted in this batch.
- Not provable in hours (open): #2, #8, #11 (Novák), #13, #14, #20, #22 (Thm 1.1 of a hard paper), #23, #25, #26, #28
  (iterated harmonic numbers: only numeric evidence), #36, #43 (tightness conjecture), #45, #52, #56, #57, #60, and the rest.

## OEIS on-main batches oe03, oe04, oe05 (main-session message 03:25 UTC): 0 flagged, 0 built
Skimmed all 210 statements; nearly all are open conjectures (Gilbreath, Carmichael totient, Lychrel 196,
powerful triples, transcendence, sums of cubes, ...). The bounded-looking ones turned out infeasible:
- oe03 a347259 (n <= 2701): the 'a n = 0' direction quantifies over all primes (open); a397456 needs primes up to
  10^12; a338423 is a geometric edge count for n <= 642 (no kernel route); a002106/a003075/a001438 are hard computations.
- oe04 a052281: g.f. of lex-minimal symmetric 4x4 contingency matrices. Needs the full period-36 quasi-polynomial for all
  n (Burnside-level proof), far beyond 2 h. a046932 (Bartholdi conjecture) is open.
- oe05 a077085: the orbits of f(x) = phi(sigma(x)+phi(x)) diverge (534 and 556 merge; past 7*10^18 after 300 steps, no cycle),
  so there is no finite certificate (open). a072218 needs a reverse-and-add delay check over all 9-digit numbers (infeasible).
No formalization-gap or trivially-true statements noticed in these three batches.

## Deep-formalization arXiv list (main-session message ~03:35 UTC)
Desk gate: proof_pending for arxiv-2505.22556, 2507.08970, 2509.01602, 2510.00679, 2608.14910;
reported_solved_elsewhere for arxiv-2606.01764; already_solved for arxiv-2610.01216. Leaseable and read:
- arxiv-2509.02841: Conjecture 1.3 (strong-tableau lower bound for the e-coefficients of chromatic symmetric
  functions of (3+1)-free posets). The statement is an open conjecture, not the paper's proved corollary; a proof needs
  far more than Stanley-Stembridge, which itself is not in Mathlib. Not doable in 3 h. Released.
- arxiv-2610.42125: the open question in Remark 1.2 (whether the log factor can be dropped in decay rates for fractional Burgers).
  Open PDE problem. Released.
Nothing built.

## Margin-guided counterexample hunt, OEIS batches oe51-oe60 (main-session message ~03:45 UTC): no hits
Filtered the 700 statements to the 211 with a finite-witness or exception-list shape, then judged margins:
- Growing margins (no hunt): Goldbach-type and short-interval prime statements (a307818, a088018, a087952,
  a208249, a223893, a218007/a218469, a258139-a258168, a275001, a283875, a399669, a360821, a071636, a100570, ...).
  Representation counts grow like sqrt(n)/log^2 n or faster.
- Not finite-witness: every '.Finite' / '.Infinite' claim, a090483 (an exception needs non-representability over all p),
  a250204 (base-6 Sierpinski: a disproof needs a covering set; the open n are known hard cases), and a335653 (the second
  conjunct alone needs about 1e6 primality witnesses).
- a397789 (no prime cube q^3 in ((p1+p2)^2/4, (p1^2+p2^2)/2) for consecutive primes p1 < p2): a hit needs
  q^3 - m^2 < g^2/4 with m the gap midpoint just below q^(3/2). Margin q^3 - floor(q^(3/2))^2 is at least 4
  (smallest values 4, 13, 19, 28, 35 at q = 5, 17, 7, 37, 11) and grows (Hall). Searched all primes q < 10^6: no hit.
- a064708/a064709 (no 9 consecutive integers with omega = 2): known searches go far beyond our reach; no new margin data.
No formalization gaps noticed. No leases taken.

## Fresh-merge pool (main-session message 04:10 UTC)
- mo-464110: PROVED and staged (pairs/mo-464110, commit 0f8ab75). Official check accepted; feasibility 9.
  Rival #124951 (marcusbuffett) was filed 29 Nov, before the statement merged.
- mo-260524: research (topology of the Hausdorff limit of bit-reversed Laver table plots); feasibility 0.
  Blocker: Laver table structure theory.
- mo-162982: research (unanswered MO question: integral inequality under a Zygmund-type log condition);
  feasibility 1. Blocker: no known proof; Weiss-Zygmund is not in Mathlib.
- arxiv-2108.09089: research (Dini condition necessary for uniqueness of large solutions; open in the paper);
  feasibility 0. Blocker: elliptic PDE theory.

## Priority + prebuild list (main-session message 04:40 UTC)
Priority (statements on main):
- mo-271260: desk proof_pending, skipped.  mo-222829: desk proof_pending, skipped.
- mo-471764: Goldie theory (semiprime + nonsingular + finite uniform dimension gives an element with I ∩ ann = 0);
  feasibility 2; lease released.
Prebuild (rival statement PRs, not on main):
- mo-209824 #125553: PREBUILT, accepted (commit 936d8bd). Lower bound alpha >= 2 via the unit lattice triangle.
  Open #125576 by the same author (an early proof?) noted.
- mo-265370 #120480: PREBUILT, accepted (commit 2c0bfb6). Coin-turning Grundy decomposition. Open #131325 (xor2k,
  30 Nov) noted.
- mo-316933 #131408: PREBUILT, accepted (commit 729c2fe). Codimension-2 maximal subalgebras of R[X].
- mo-290208 #160131: formula agrees with brute force for all permutations, n <= 6; feasibility 2 (all-n optimality
  proof for rotate/swap word costs). Not built.
- arxiv-2511.23074 #109538: entropy monotonicity for a geometric flow; feasibility 0.
- mo-209042 #154663: Brownian-motion probability bounds; feasibility 1 (Mathlib Brownian API thin).
- mo-245482 #158137: three-part statement incl. a Hoeffding-type bound for a fitted mean; feasibility 1.
- arxiv-2611.10081 #110915, mo-409028 #112782, mo-451877 #147158: no statements/<id>.lean in the PR head
  (batch or other files); skipped.

## On-main pool, 45 ids (main-session message 04:55 UTC): 0 staged. All leases released.
Desk 409: mo-296211, mo-373917, mo-287933, mo-504364, mo-320844, mo-275557, mo-322045, mo-51085, mo-14435 (proof_pending);
mo-325520, mo-507680, mo-78026, mo-308142, mo-413633 (reported_solved_elsewhere).
Leased, read and released (not feasible in about 30 min):
mo-495487 (G_delta topology Lindelof number), mo-362145 (polynomial gcd densities), mo-106551 (decidability over Q_p),
arxiv-2507.03676 (extension threshold), mo-507228 (lcm/product partitions for all k, open), mo-515540 (log remainder infinitely often),
mo-456603 (pcf scales), mse-4877902 (infinitely many primes next to highly composite numbers), mo-515744 (every odd prime starts a
3-AP of primes, open), mo-144220 (free group factorization bound), mo-509986 (smooth/squarefree neighbours infinitely often),
mo-134596 (formal smoothness descent for schemes), arxiv-2103.04040 (p-bases of size 2), mo-220406 (ind-objects of manifolds),
mse-4173323 (ellipse perimeter algebraic times pi power), mo-391112 (Banach property V1 not V), mo-217638 (C_{3/2} not C_1 field),
arxiv-2609.17879 (entropy of arcs on surfaces), mo-392690 (computable envelope ranks), mo-417099 (stable periodic 3-body orbit),
mo-515272 (semialgebraic zero limits), mo-467751 (every count attained, open), mo-444412 (tensor rank direct sum),
mo-278179 (odd perfect number bound), mo-466230 (Goldbach-type twin primes), mo-236296 (random walk first moment bound),
mo-235589 (closed balls on geodesic surfaces), mo-343425 (irrational derivative values), mo-44865 (fully composite iff
largely composite: the easy direction holds since p(n) = n^(d(n)/2); the converse matches up to 2e7 but has no proof),
mo-74932 (w^4+5x^4+25y^4+125z^4 universality), mo-333509 (Luzin N map with uncountable fibers on a positive-measure set).

## Counterexample hunt, 8 ids (main-session message 05:23 UTC): 0 staged, all leases released
- mo-515117: Goldbach-type sums of prime-quadruplet members; growing margin, no finite counterexample shape.
- mo-97194: with mu = id this is exactly Kelly's conjecture (regular tournament on 2k+1 vertices splits into k Ham cycles);
  known true for large n and checked for small n, so no counterexample is in reach.
- arxiv-2003.09162: edge bound 3|V|-8 for 3-flow-critical graphs (open conjecture); the search space is large and needs a
  flow-criticality test per edge contraction. Not attempted.
- mo-239974: dual Euler totient of boolean intervals is nonzero; needs subgroup lattices of finite groups (no GAP here).
- mo-209953: class-size characterization of A_n; group theory, no small search.
- mo-105865: desk reported_solved_elsewhere.
- mse-4632595: F(m+n)-F(n) prime for some n; every m < 400 coprime to 6 has a witness with n <= 640 (worst m=191,
  n=640). No counterexample; the general statement is open.
- mo-386233: k non-isomorphic products of two simple groups of equal order; needs simplicity of PSL(2,q) families
  (not in Mathlib). Not feasible.

## HELD (formalization gaps; user approval required; not staged, not filable)
- oeis-a271673: statement `∀ n, 0 ≤ a n` over ℕ is trivially true. HELD.
- oeis-a350417: `a` is the literal data list, so main holds by decide. HELD.

## Old rival statement-only PRs (main-session message 06:00 UTC): 0 built. No desk calls, no leases.
- mo-270375 (#235697 SirMacke): H^2(SO(N); Z/2) and H^2(SO(N) x C2) via H2IsoTo; algebraic topology of Lie groups,
  not in Mathlib. Feasibility 0.
- mo-259014 (#235109): BMO-Sobolev inequality ||grad u||_{2p} <= c ||u||_BMO ||D^2 u||_p; harmonic analysis. Feasibility 0.
- mo-156569 (#228490; also in deepqntm #185813): coherence (finitely generated kernels) for path algebras of non-Dynkin
  quivers; representation theory. Feasibility 0.
- oeis-a399821 (#228274; also minimumnz #226803): infinitely many maximal prime clusters (Hardy-Littlewood k-tuples). Open.
- mo-110710 (#227427): H^1_0 weak Laplacian vanishes a.e. where the gradient vanishes; Sobolev theory. Feasibility 1.
- mo-284408 (#222021 zggf-zggf): rational extremal rotation numbers of words (Calegari-Walker). Feasibility 0.
No rival proof PRs found for any of the six.

## Window 2026-12-03..12-04 old rival statement-only PRs (main-session message 06:28 UTC): 0 staged
Counts: 3396 open PRs created in the window; 723 titled with a single id, author allowed, not in exclude_ids.txt;
8 left after dropping ids whose statement or proof is already on main or that are flagged in content/open_review.json.
4 statement-only (PR head has statements/<id>.lean, no proof):
- mo-224081 (#187776 mucoucah): additive-torsion-free finite-rank ring = subring + nilradical up to index; rated 1.
- oeis-a245713 (#187828 gabriellignelli): rated 7 (planned (b^p)^2 + p coding with orderIsoOfNat), but SKIPPED:
  batch PR #200370 (PythonProgrammer77) contains proofs/oeis-a245713.lean (a rival proof).
- mo-419965 (#191591 APRO16202): q-series density positivity and summing to 1; rated 2.
- mo-226124 (#191837 z7Bri): first player wins 3x3xω ordinal Chomp (inductive Wins); infinite game tree; rated 2.
The other 4 (mo-264567 #189609, oeis-a084618 #189837, oeis-a378125 #190155, oeis-a389638 #190499) have no fetchable
pull/<N>/head ref.
