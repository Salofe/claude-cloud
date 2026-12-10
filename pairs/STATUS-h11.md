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

## Margin-guided counterexample hunt, OEIS batches oe41-oe50 (started 03:47 UTC 10 Dec)
700 statements; about 70 are ∀n ∃-representation claims and about 30 have explicit thresholds. Most are Sun-style
representation conjectures whose counts grow (no thin margin), so they were not hunted. Margins measured:
- a394657 (Goldbach over the greedy 3-smooth-gap primes A393798): the sequence holds about 42% of the primes up to 2e6;
  counts grow; no hunt.
- a394752 (octal game .404, last P-position 286): G computed to n = 300,000 (50x the 6,000 check); zeros are only
  0, 1, 2, 20, 28, 86, 286; max G = 256. No counterexample.
- a375580 (x+y+z = n with xyz a cube, a(n) > 0 for n > 176): the minimum count per dyadic window grows
  (2 at 2^8..2^11, 5 at 8e3..3.2e4, 13 at 6.4e4..1.28e5); no zero to 130,000. Margin grows.
- a375286 (|sum_{k<=n} (-2)^Omega(k)| < n for n >= 3078): a(n)/n oscillates with period x4 (pole of
  1/(1+2^(1-s)) on Re s = 1). Peak |a/n| per x4 block: .9757 .9805 .9854 .9816 .9788 .9778 .9776 .9781 (to 1.7e10).
  The limit is about 0.978, a margin of 2.2%; the conjecture looks true. No hit to 1.7e10.
- a376055 (den - num of a greedy Egyptian sum = 1 for n >= 15): exact to n = 19 (D has 3,457 digits). Structure: with
  S = 1 - 1/D, the next numerator is r = k - (D mod k) and a stays 1 iff r | D^2. D carries every odd prime below k,
  so this is generic. No hunt.
- a384955 (digit multinomial = n only for 1, 1512): every digit multiset with d <= 17 digits was checked, so all
  n < 1e17. No other hit.
- a379505 (a(n) = 1 iff n = 2^k): sigma(n) must be odd (n = m^2 or 2m^2) and T0 = (sigma - 2n + 1)/2 >= 0.
  All n = m^2, 2m^2 with m <= 2e7 and T0 <= 2e6 checked (3,885 cases): none with exactly one split.
- a365740 (longest phi-nondecreasing subsequence, a(n)+2 < b(n) for n >= 31957): computed to n = 2.048e8; the minimum of
  b-a-2 per doubling block grows (1, 15, 42, ..., 113,901). No hunt.
- a394957 (Pascal-row sumset non-maximal iff the listed families): checked n < 1700 (hash mod 2^61-1). No mismatch.
- a389860 (totient fibres of size 1/2/3 never have an integer mean): every fibre with k <= 4.5e7 checked (phi to 3e8):
  no size-1 fibre; 2.63e6 size-2 fibres all have odd sums; 975k size-3 fibres all have sum not divisible by 3.
- a380354 / a380414 / a380415 (nested totients become eventually constant): last exception is 186 / 1109 / 319, the
  stated thresholds, up to n = 1e5 / 1e5 / 3e5. With primes the trajectories never merge, so the cost is O(n^2).
- a395008 (spread records satisfy a(n) = 4 a(n-5) for n >= 13): all 52 records to 3e7 obey it.
- a367857 (least base with (b+1)^n a palindrome is C(n, n/2)+1): no smaller base for n <= 60 with b <= 2e5 (complete for
  n <= 20); a run for n <= 30 with b < 1.552e8 (complete for n <= 30) is going.
- Not hunted (margin grows or open-problem type): a361469 (needs an odd multiperfect number), a377879, a383578 (Wilson
  primes), a362527 (prime gaps < sqrt(2p), true far past 2^64), a386703 (probability ~3/q(n)), a399995, a352503-a352632,
  a387790, a389523, a390730, a390762, a398551, a360930 (rep counts grow like sqrt(n)/log^2 n).
- Dropped for runtime: a354255 / a355895 (A090252/A354790 parity). The naive simulation is O(n^2) because small
  composites stay blocked; it reached 6e4 terms with no mismatch.
- a366724 (first index of n in A366574 = (n-1)(n^3+3n^2-10n+72)/24): simulated 3e6 terms; the formula holds for n <= 91.
- a367857: complete for n <= 30 (every base b < C(n, n/2)+1 tried); no smaller palindrome base.
- a363295 (every unitary weird number is 10 mod 20): sigma* sieve to 1e9; all 51.1M unitary-abundant n with another
  residue were tested by exact subset-sum DFS (no timeouts) and all are unitary semiperfect. Holds to 1e9.
- a352542 (89 trajectory: 9 a(n) < a(n+1) for n > 50): holds to n = 4000 (3,976-digit terms). Structure: terms start
  with 10/11 and contain 0 and 9, so they stay odd and x + desc(x) > 9x; zero counts grow (~10% of the digits).
- a356976 (least m separating k^3+3k, k <= n, is the least power of 3 >= 3n): holds for 15 <= n <= 6000.
- a359337 (unique max coefficient of prod_k sum_{i<=k} X^p_i): ties only at n = 2, 5, 6 for n <= 120.
- a355144 (real-rooted partition polynomials, blocks of size >= 3 marked): real-rooted for n <= 80 (Sturm counts);
  the run to n = 300 is going.
- a394782 / a396018 / a392672: not hunted. a394782: a failure needs ~0.6p consecutive non-primes among p#/d + d;
  the chance per n is about p^-1.07, about 0.06 expected over n <= 300, at 2,800-bit primality tests. The other two
  need exact minima far past the data.

## Pack 3 (main, 03:50 UTC; corrected 03:57 and 04:10) — re-filtered 05:10 UTC
- On main already: mo-381990 (proved), oeis-a379732, a399147, a099119, a360917. Skipped (not prebuild candidates).
- h3 took mo-362487 mo-370703 mo-418244 mo-425441 mo-431089 mo-160695 mo-178695 mo-181336 mo-381139 mo-386516.
- STAGED: mo-83962 (statement #106702), accepted. Early rivals #106710 and #226114.
- Skipped as research or open: a387201 (twin primes 32*3^k +- 1 only at k = 4), a227281 (primorial AP differences), a235453
  (no-three-in-line < 2n), a363059 (Infinite), a399821 (prime k-tuple clusters), a261918 (three base-5 palindromes,
  Cilleruelo-Luca-Baxter, heavy), a390367 (prime-neighbour walk terminates for every base), a342559 (sphere-packing
  records, needs exact optimal radii), a104772 (needs Goldbach for every 2k: goldbachLo = 0 breaks the decoding).
- mo-494933 (Computable₂ generator of totally balanced hypergraphs) is true by filtering a decidable predicate, but a
  Computable₂ proof through bounded quantifiers over embeddings is heavy engineering. Not attempted.
- mo-347062 and mo-353871 (statement PR 228955) are next.

## Counterexample-hunt packs 4 and 5 (main, 05:23 and 05:39 UTC)
- arxiv-2607.23004 (exact t(N) for AP-intersection families): the authors checked N = 3..12 exhaustively; N = 1, 2 also
  match the formula (checked by hand). Open for N >= 13. Released.
- mo-508996 (a rigid generating triple of involutions exists): A5 has 2,280 generating involution triples, 38 orbits
  under conjugation. Orbit counts grow with |G|, so an example is implausible, and proving none exists would need CFSG.
  Released.
- mo-91350 (Wagstaff primality test via S_i = 8S^4-8S^2+1): matches isprime(W_p) for every p = 1 mod 4 below 1200.
  Released.
- mo-491655 (Sun congruences for sum a_n(2) mod p^2): all four parts hold for every odd prime < 140 (all
  representations x^2+5y^2 checked). Released.
- mse-3257373 (floor zeta(-n) prime only at n = 23): checked n <= 1200 via -B_{n+1}/(n+1) and BPSW; only n = 23.
  Released.
- arxiv-2302.05784 (cyclic subgroup graph: even order, Z_n minimal): edgeCount(G) = sum over cyclic subgroups of
  omega(|C|) = sum_g omega(ord g)/phi(ord g). GAP SmallGroups: every non-nilpotent group of even order <= 300 (orders
  with <= 300 groups) satisfies it. Extended to even orders 302..600 (<= 300 groups; 512 not in the library) and orders 192 and 288 in full: the minimum ratio E(G)/E(Z_n) is exactly 1 (ties: S3, SmallGroup(192,1) = C3 x| C64). Families C_q x| C_{2^a t} (x C_m) for q <= 13, a <= 9 never go below 1. Tight but holds.
- mo-120814, mo-468145: not finitely testable in a fileable way (a Polyhedral proof in Lean; existence of a polynomial).
- arxiv-1908.03801 (equal word measures imply Aut-equivalent; Amit-Vishne / Shalev type): open, no finite witness.
- arxiv-2503.11734 (DFA for records of quadratic-irrational walks): not testable.
- mo-457890 (necklace cut-and-permute; the formalization fixes the permutation BEFORE the data): no counterexample for
  k=2, n<=8 or k=3, n=6. Swapping two pieces (e.g. perm (1,0,2)) always works in those ranges.
- mo-153208 (the subgraph poset of n-vertex graphs has no nontrivial automorphism): Hasse diagram built for n = 5, 6, 7
  (34 / 156 / 1,044 classes); only the identity automorphism (VF2 with rank labels).
- arxiv-2310.05248 (left side covered by <= deficiency disjoint paths): every bipartite graph with (m,n) up to (4,4) and
  (5,3) satisfies it.
- oe41-50 extra: a370394 (5x+1 / x/3 map) has no cycle and no divergence for starts below 1e11; a355144 is real-rooted
  for n <= 250.

## Pack 6 (main, 06:00 UTC): statement-only files inside old SirMacke batch PRs
Statements fetched via git (raw refs/pull URLs gave 404). No rival proof PR exists for any of them, and no batch carries
a proof of its own id. All six were skipped as research-level for a 15-min timebox:
- mo-286173 (PR #236458): charFn of densities with |f'| <= eps f decays like 1/|x| and no better. Fourier-analysis
  research with an existential counterexample part.
- mo-289250 (PR #235697): comparison of two curvature-defined ODE curves at pi/2 for all mu > 1, w, Delta. Needs
  quantitative ODE estimates.
- mo-155201 (PR #229053): classification of foliations of compact orientable surfaces with boundary by circles (annulus
  or torus). Manifold theory far beyond Mathlib.
- mo-147229 (PR #228274): dimension of the Fano scheme of lines of smooth Fano complete intersections. Algebraic geometry.
- mo-130013 (PR #227793): number of embedded primes of a 4-generated ideal <= product of degrees. Research commutative
  algebra.
- oeis-a194696 (PR #227427): eventual equality A194441(2^k+n) = 2 A194693(n). An infinite-stage self-similarity of
  toothpick structures with no finite witness either way.

## Window slice 2026-12-07..08 (main, 06:28 UTC): rival statement-only PRs
- Listing: 96 half-hour windows, 16 lost to the GitHub rate limit; 3,509 open PRs; 932 single-id titles after excludes and
  author filters.
- Statement test (raw refs/pull): 151 STMTONLY, 460 with a proof in the same PR, 131 with no statement file, 69 already
  on main. Flagged list (content/open_review.json): none of the staged ids appear.
- Triage: most of the 151 are research-level (analysis, AG, categories with big custom structures, probability).
  Rated 7+ and built:
  - STAGED mo-203931 (#226711): fibre-product square is Cartesian.
  - STAGED mo-26294 (#226088): all triples independent iff 2n <= 2^r. CAUTION: the older, different statement #154166
    is still pending.
  - STAGED mo-397275 (#226751): discrete Feynman-Kac formula.
  - STAGED mo-498332 (#226781): adjunctions between skeletal categories. CAUTION: the older, different statement
    #156546 is still pending.
  - STAGED mo-114015 (#226254): Coxeter element of nil-Hecke acting on f(x_m) gives the divided difference.
  - STAGED mo-253356 (#228791), plus an alternative proof for the older statement #110006; both accepted.
- Skipped with a rival proof PR: mo-303633 (#147351), mo-212568 (#188465).
- Looked at and rated < 7: mo-269408 (custom game theory), mo-337233 (needs an irreducible subalgebra; the 1-dim cases
  fail), mo-155179 (needs a Pruefer direct-summand theorem), mo-463096 (research), mo-16746 (second-derivative calculus),
  mo-435600 / mo-179798 / mo-342050 (large custom category structures), mo-148627 (W1 lower bound).
- Later in the slice (07:00-07:25 UTC):
  - STAGED mo-301548 (#228783): [a,b) ~ [a',b'] in char 2 via explicit inverse AlgHoms. CAUTION: the older #164152 uses
    Mathlib quaternions with N = u^2+uv-av^2. As far as I can see, the norm form of K(i) for i^2 = a i + 1 is
    x^2+axy+y^2, a different Artin-Schreier class, so #164152 may be false as stated. Not verified; not attempted.
  - STAGED mo-244240 (#228466): Kepler level set compact iff E < 0.
  - mo-498332: also an accepted proof for the older statement #156546 (proof_for_statement_156546.lean).
  - Re-query of the rate-limited windows: 52 more single-id PRs, none statement-only (43 hasproof, 9 nostmt).
  - Not built (heavy, > 1.5 h each): mo-332079 (finrank of degree-d forms through collinear points; Mathlib has
    Projectivization.card_of_finrank but no finrank_homogeneousSubmodule), mo-16746 (second-derivative calculus plus
    Mathlib's Laplacian), mo-148627 (W1 with couplings), mo-219176 (rank of permMatrix - 1), mo-143710 (alternating sum over
    connected graphs), mo-73538 (convexity iff Hessian PSD for MvPolynomial), mo-307106 (Jarlskog identity under unitarity).
- Slice total: 8 ids staged (mo-203931, mo-26294, mo-397275, mo-498332 (+alt 156546), mo-114015, mo-253356 (+alt 110006),
  mo-301548, mo-244240), all accepted by check.sh with the rival statement in place, overlap OK.
- 07:25-07:35 UTC additions:
  - STAGED mo-16746 (#226656): angular momentum operators: sum of L_ij^2 = |x|^2 Lap - E^2 - E.
  - STAGED mo-73538 (#226858): polynomial on R^3 is convex iff its Hessian form is PSD.
  - Rival re-check at 07:31: mo-203931 only #226711; mo-301548 #228783 + #164152 (statements); mo-244240 only #228466;
    the rest were blocked by the GitHub secondary rate limit (shared token). Raw main: no staged id has its statement or
    a proof on main. RE-CHECK RIVALS BEFORE FILING.
- Slice total: 10 ids staged (mo-203931, mo-26294, mo-397275, mo-498332 (+alt 156546), mo-114015, mo-253356 (+alt
  110006), mo-301548, mo-244240, mo-16746, mo-73538).
