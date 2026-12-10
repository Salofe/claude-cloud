# Helper h7 status (slice 1060..1207 of lefttosolve/push/candidates_all.json)

10 Dec 2026, ~01:20 UTC.

- Slice exhausted: all 148 ids (A250390..A269778, Barker/Hardin array families) are already SOLVED on the
  site (checked /api/problems/<id> for every id; solvers schulzee, jleguina, ...). They all have statements and
  proofs on upstream main (fresh clone 10 Dec 00:04 UTC). Same finding as h1/h3/h5/h6/h8.
- Remaining pools checked:
  * data/extra2.json: 168 OEIS rows without statement, all research-level or with rival PRs.
  * 6,157 OEIS statements on main without proofs; 3,289 have no open PR with the id in the title
    (scan of all 8,896 open oeis PR titles); after removing primes/digits/asymptotics etc. ~640 remain, all
    research tail (Sun representation conjectures, permutation/sequence-appearance claims, ...).
  * A formalization gap: statements/oeis-a029766.lean (unary-binary trees) counts labelled trees with
    max degree <= 3 times a root: 9 at n = 3, but the formula gives 12 (OEIS data 12). The statement is
    false; a disproof is a formalization-gap disproof (needs the user's OK, U4). Rival PRs 214875, 154882
    are already open on that id.
- Pivot: MathOverflow questions without statements (data/extra3.json.gz), my partition id % 6 == 1
  (h6 announced id % 6 == 5). Scanning all ~50k open PR titles first to avoid ids that rivals already filed
  (e.g. mo-306781 Gray codes for combinations already has 2 open PRs by zarnab222-dev).

## Update ~02:40 UTC: snipe prep for rivals' statement-only PRs

Fresh pairs are not available (see above), so I switched to CLAUDE.md play (1): prove rivals' pending
statement-only PRs so the main session can file the proof the moment each statement merges (filing
earlier is rejected as filed-early). Scanned all 49,939 open PR titles (scratch list) and fetched PR heads
with git. Each prepared proof is under pairs/<id>/ (proof.lean, rival_statement.lean, meta.json with the
statement PR number and the "file only after merge" rule). All passed the local official check.

| id | rival statement PR | notes |
|---|---|---|
| mo-424795 | #236102 (meat-daemon-404) | 2x2 Hermitian eigenvalues |
| mo-124552 | #236100 (meat-daemon-404) | truncated SVD Frobenius identities |
| mo-55995 | #236051 (meat-daemon-404) | finite subgroups of GL2(C): det root of unity, invariant form |
| mo-499982 | #159291 (brandonbodily) | CapturedKiller max = N-1 |
| oeis-a324249 | #241160 (bigdegenenergy) | finite Collatz computation |
| oeis-a147638 | #241191 (bigdegenenergy) | DISPROOF of a mistyped statement: needs user OK (U4) |
| oeis-a036492 | #241152 (bigdegenenergy) | DISPROOF of the misprinted formula: needs user OK; id settled elsewhere (low value) |
| oeis-a222072 | #241193 (bigdegenenergy) | real proof (zeta(2), zeta(4)); id settled elsewhere on the site (low value) |

Caveat: these statements may be flagged in human review (several only loosely match their source), and
some statement PRs are days old and unmerged. File each proof only if its statement merges unchanged.

## ALERT 04:56 UTC: statements are merging in bulk NOW (PRs #104k-#158k merged 04:29-04:43)

bigdegenenergy files a proof within ~1 minute of each statement merge (mo-369751: 1 s before us;
mo-278779: our proof was ready, nobody on our side filed). To score, a watcher must file
pairs/<id>/proof.lean the moment statements/<id>.lean appears on main. pairs/READY-h7.tsv lists every
prepared id with its statement PR number; the oldest PR numbers merge first (marcusbuffett 150k-160k,
AndrewG179 165k-170k next).

## Update ~04:00-04:40 UTC: more snipe-prep proofs (same rules: file only after the statement merges)

Machine-readable list: pairs/READY-h7.tsv (97 entries). Each id was checked (gh search + main ls-tree) when
prepared: only the rival statement PR was open. mo-143909 is LOST (statement already on main, rival proofs filed).
Intended disproofs (docstring says the claim is refuted): mo-389425, mo-143728, mo-505990, mo-445329,
mo-103200, mo-116080, mo-359939. Formalization-gap disproofs needing user OK (U4): oeis-a147638,
oeis-a036492, oeis-a264155.

| id | rival statement PR | notes |
|---|---|---|
| mo-103200 | #168111 (AndrewG179) | DISPROOF (intended per docstring: its negation is the counterexample): 1 has no additive inverse in N |
| mo-107820 | #167664 (AndrewG179) | tensors with PUnit vanish; the third map is 0 but 1 (x) 1 is nonzero via lid |
| mo-112013 | #169093 (AndrewG179) | transport isos through G and the unit iso F G = id |
| mo-115039 | #168090 (AndrewG179) | coefficients 0, m, m+1 give u1 = 1 and u1 = 0 |
| mo-116080 | #169635 (AndrewG179) | DISPROOF (intended per docstring): q = 2, (BC) e0 = mu^2 e3 but (CB) e0 = q mu^2 e3 |
| mo-127743 | #169659 (AndrewG179) | entrywise product rule; (CN - NB)M + N(BM - MA) = CNM - NMA; same for mulVec |
| mo-142818 | #169714 (AndrewG179) | cubic negative on (9/2, 6) |
| mo-143143 | #168424 (AndrewG179) | center nontrivial + Cauchy gives central order-p subgroup; converse by card G = card(G/K) * p |
| mo-143728 | #169744 (AndrewG179) | DISPROOF (statement tests a false proposal): ZMod 4 gives 8 vs 4 points |
| mo-143909 | #109609 (harryxo) | **LOST** locally cyclic iff f.g. subgroups cyclic: Finset induction into a single zpowers; converse via closure {a,b} |
| mo-16655 | #167820 (AndrewG179) | det((AB)^T AB) = det(A)^2 det(B^T B); part 2 is integral_image_eq_integral_abs_det_fderiv_smul |
| mo-181765 | #165296 (AndrewG179) | cancel a smul x; substitute y = a x |
| mo-182256 | #150685 (marcusbuffett) | convex hull commutes with linear maps; rows of MN are rows of M times N; inverse via nonsing_inv |
| mo-192276 | #168071 (AndrewG179) | g moves a to b; conjugates h g h^-1 with h(a)=a, h(b)=a+n+1 are pairwise distinct |
| mo-206998 | #155318 (marcusbuffett) | Statement is vacuous-looking (minimizer is the constant 0); proofs of vacuous statements may not be merged. Low value. |
| mo-220736 | #169204 (AndrewG179) | Explained multiplicities are bounded by the total count, so the bounded enumeration is complete |
| mo-224658 | #167717 (AndrewG179) | r a = e then R.mapIso a then e^-1; uniqueness by cancelling e.hom |
| mo-225402 | #160751 (romechenko) | DFT of correlation: swap sums, translate x -> x - sigma y, character multiplicativity |
| mo-236172 | #165930 (AndrewG179) | fix hypotenuse 1, b -> 0 forces 2 <= C(1)^2 b |
| mo-23884 | #165697 (AndrewG179) | sInf monotonicity; G increases along steps (monotone or W-invariant) |
| mo-247982 | #154378 (marcusbuffett) | p=2: 3,5 prime, 9 = 3*3; odd p: 2 divides p+1 |
| mo-252434 | #164045 (bry789123-star) | Wielandt: a b^(n+1) - b^(n+1) a = (n+1) b^n, b^n never 0, so n+1 <= 2/a//b/ for all n |
| mo-25759 | #158687 (marcusbuffett) | logistic injective + telescoping along a walk; converse with component indicator |
| mo-263348 | #170080 (AndrewG179) | eta = e.hom then yonedaMap; Yoneda: phi determined by its value at id; surjectivity via naturality of e.inv and psi |
| mo-27763 | #170121 (AndrewG179) | Chip-by-chip rotor routing equals bulk split: closed form of dispatch by induction |
| mo-278779 | #158239 (marcusbuffett) | sup norm on R x R: x = (1,0), y = (1/a, 2/a) passes at a, fails at a/2 |
| mo-278893 | #168428 (AndrewG179) | uniform equivalence of /x-y/ and min(/x-y/,1); x = 0, y = 2 breaks contraction |
| mo-284972 | #170159 (AndrewG179) | constant 1 has degree 0 not 1 |
| mo-287325 | #165199 (AndrewG179) | Flip a variable outside the falsified clause: non-model count is never 1 for n > 3. |
| mo-294644 | #167855 (AndrewG179) | coeff via coeff_X_add_one_pow; a = 1 gives coefficient n at k = 0, never eventually constant |
| mo-299073 | #155420 (marcusbuffett) | coprime to y-primorial iff minFac > y; fiberwise count by minFac; part 2 uses one prime > y on S |
| mo-299137 | #168128 (AndrewG179) | s = inclusion gives 1 in boundaries, so mkQ 1 = mkQ 0 |
| mo-301839 | #168017 (AndrewG179) | along the axes a(0,t) t = 0 and b(t,0) t = 0 near 0, contradicting continuity at a nonzero value |
| mo-337578 | #158796 (marcusbuffett) | target c -> single c 1 has unbounded support |
| mo-340089 | #168045 (AndrewG179) | f = constr of 1/x_i; uniqueness by Basis.ext; conic = xyz f on the basis; conic(a p) = a^2 conic p |
| mo-352518 | #164293 (bry789123-star) | monic degree 2: irreducible iff no roots; sqrt(-c) root when c <= 0; algebraically closed C |
| mo-352931 | #160855 (vince-gonzalez) | Complete graph connected; common neighbour exists when /V/>2. Trivial; review may flag it. |
| mo-354580 | #165329 (AndrewG179) | eigen-decomposition (v +- sigma v)/2, uniqueness from sigma v = a - b |
| mo-357167 | #169361 (AndrewG179) | D(Dx) = (dA + A^2) x by d^2 = 0 and the Leibniz rule; x = 1 for the converse |
| mo-359009 | #165464 (AndrewG179) | dual vectors separate points; exactness transfers; dualMap_surjective_iff |
| mo-359939 | #168441 (AndrewG179) | DISPROOF (intended per docstring): 0 = (-1) + 1 with -1 = dbar(-2x) and 1 harmonic, so neither decomposition is unique |
| mo-369751 | #128044 (bry789123-star) | split U = (U minus V) + (U inter V); coprime disjoint prime products; gcd via Nat.gcd_mul_right |
| mo-370785 | #166115 (AndrewG179) | running-minimum induction; dense range hits the open set f < t |
| mo-372602 | #167722 (AndrewG179) | explicit translation flow; velocity (1,0) gives the symplectic gradient of H = y; iterates shift x by n |
| mo-376903 | #169080 (AndrewG179) | Phi = exp (no zero), Psi = exp - eps/2 (has a zero); empty vs nonempty fibers |
| mo-38411 | #164085 (bry789123-star) | Divisor sum of k-distinct-prime indicator = C(omega(n),k) via bijection with k-subsets of prime factors |
| mo-389425 | #168132 (AndrewG179) | DISPROOF (statement tests a false proposal; intended negative answer): identity kernel has rank n+1 > n |
| mo-390325 | #170558 (AndrewG179) | Coefficient comparison: X^3 divides product forces a vertex/atP zero |
| mo-394791 | #158546 (marcusbuffett) | B(a+l,a+l) - B(a,a) = 2B(a,l) + B(l,l); coset algebra |
| mo-395560 | #167741 (AndrewG179) | p = X, m = 1 gives nabla 0 = 1 |
| mo-402357 | #164049 (bry789123-star) | geometric sum < p^k; pairing d with n/d makes sigma(n) divisible by 4 (resp. 3) |
| mo-407050 | #167859 (AndrewG179) | Unit facts; ker 0 = top has finrank 2; sigma () = 0 forces sigma = 0 |
| mo-413523 | #226176 (Volkopat) | Explicit order iso P_{i,j} to Fin (j-i-1) -> Bool via elements strictly between i and j |
| mo-417131 | #168177 (AndrewG179) | second coordinate is +-1, flips sign under deck; IVT along (t,0) gives a zero |
| mo-417198 | #165403 (AndrewG179) | finite lattice; covby via U + span x; interval above U = subspaces of the quotient = subspaces of K^i |
| mo-418696 | #170688 (AndrewG179) | Q = u + u* + (1 - p) with u = st(ts)*; central q would give 1 = t*s*q t s = 0 |
| mo-426463 | #151001 (marcusbuffett) | xyz = -xyz by four anticommutations; unital case 1 = -1 |
| mo-436583 | #168430 (AndrewG179) | trivial rep: End contains 1 and a unipotent matrix; Discrete homs are subsingleton, so not faithful |
| mo-445329 | #168219 (AndrewG179) | DISPROOF (intended per docstring): n = 2, t = 1, R = (1/2) id, A = E12, B = E21: AB != BA |
| mo-451607 | #165690 (AndrewG179) | b(y) = 2 sqrt(min /y/ 1); solutions 0 and t^2 |
| mo-461229 | #169475 (AndrewG179) | chain-rule derivatives; integrand = exp(-k^2(t+s)) exp(2k^2 r), integral_exp_mul_Iic |
| mo-462317 | #156585 (marcusbuffett) | Distributive lattice cancellation; Gauss lemma and lcm over Z. Trivial; review may flag it. |
| mo-482623 | #181952 (vince-gonzalez) | Direct Mathlib lemma. Trivial statement; review may flag it. |
| mo-486723 | #165408 (AndrewG179) | continuous on compact disc => bounded by M; r = 1/(2(/M/+1)) gives norm 1/r > M |
| mo-487411 | #154919 (marcusbuffett) | i e = e smul 1 is a hom; both g*i(e) and i(e)*g equal e smul g |
| mo-496150 | #165584 (AndrewG179) | u = p^(a+n) c |
| mo-498723 | #167957 (AndrewG179) | Pure logic. Trivial; review may flag it. |
| mo-503825 | #169502 (AndrewG179) | (uv)' = u'v + uv', (uv)'' = 2u'v' - 2uv, (uv)''' = -4(uv)' |
| mo-505990 | #168435 (AndrewG179) | DISPROOF (intended: statement docstring says a disproof on this family refutes the source identity): f = 2 + sin x at x = pi/2 gives -2/9 vs 2/9 (the identity forces f'' = 0) |
| mo-58984 | #167800 (AndrewG179) | z = y/x; ultrametric trichotomy for x + y = 1 |
| mo-61999 | #169538 (AndrewG179) | variation-of-constants formula by induction; //S^k x// <= (a+b)^k //x// and squeeze |
| mo-62719 | #159580 (marcusbuffett) | RHS - LHS = v^T (g + c(gJ - Jg)) v using J^T = -J; that matrix is symmetric |
| mo-63272 | #168085 (AndrewG179) | dF B = wedgeF (B - A); kernel line injective; cyc with zero F vanishes |
| mo-76443 | #168116 (AndrewG179) | colon adjunctions via mem_colon; last part is annihilator_map_mkQ_eq_colon |
| mo-82866 | #165360 (AndrewG179) | Explicit Hodge star; s dy evaluated on dy forces value -1 at (1,0) |
| mo-84305 | #165556 (AndrewG179) | edges lie in reachability classes; walks stay in any setoid containing all edges |
| mo-86316 | #168478 (AndrewG179) | Factorisation through T via choice. Elementary. |
| mo-86859 | #168484 (AndrewG179) | Direct Mathlib lemma. Trivial; review may flag it. |
| mo-94884 | #160039 (marcusbuffett) | g = f + bump * (z - f x), bump supported in a ball inside U complement |
| oeis-a081053 | #190924 (sia536918-cell) | Bounded reformulation plus decide +kernel for k <= 108. Finite data check; review may flag it. |
| oeis-a147298 | #168371 (AndrewG179) | rad multiplicative on coprime triple; scan is the min over coprime m <= n/2, symmetry m <-> n-m |
| oeis-a147301 | #168006 (AndrewG179) | Symmetry m <-> n-m of score; least maximizer lies in lower half |
| oeis-a176042 | #190890 (sia536918-cell) | coin-change list DP proven equal to the WF-recursive cnt; decide +kernel on the DP (a 17 in ~5 s). Avoid norm_num on cnt (OOM). |
| oeis-a180638 | #190788 (sia536918-cell) | Cube-root rational bounds and floor characterisation for each of the 73 listed values. Data-check statement; review may flag it. |
| oeis-a248370 | #162932 (jagraj28) | terms are odd primes >= 3; q+2 qualifies with residue 2; otherwise primes in (q, 2q] have even residue p - q |
| oeis-a264155 | #168264 (AndrewG179) | DISPROOF of a misformalized statement (writes sigma(m)^k divides m; OEIS means m divides sigma(m)^k): no m qualifies for n = 2. Formalization-gap disproof: needs user OK (U4). |
| oeis-a308344 | #163053 (jagraj28) | lesser twin primes = {3} + 6j-1 over twin ranks; count shift gives nth L (k+1) = 6 nth R k - 1 (also when finite: both 0) |
| oeis-a327910 | #190492 (sia536918-cell) | decide +kernel on listed data rows. Data-check statement; review may flag it. |
| oeis-a362451 | #190773 (sia536918-cell) | decide +kernel on listed Gilbreath values. Data-check statement; review may flag it. |

## Update 05:00-06:20 UTC: 52 more snipe-prep proofs (same rules: file only after the statement merges)

All passed the local official check (lint + tools/check.sh with the rival statement) and the overlap check.
Statement merges were at PR ~#114k at 05:57 UTC, so these (PRs 150k-244k) should merge later today; the
h7 merge watcher (main poll every 40 s) messages the main session when one lands.
Disproofs here: mo-208354, mo-421011, mo-44704 are genuine counterexamples to the stated claim;
oeis-a166597 is a formalization-gap disproof (fails at p = 2) and needs the user's OK (U4).
mo-179340 is a kernel certificate (360 states) whose check takes ~2-3 min (well under the 30-min limit).

| id | rival statement PR | notes |
|---|---|---|
| mo-58586 | #153722 (marcusbuffett) | LCP iff support system |
| mo-281249 | #170141 (AndrewG179) | truncation monotonicity |
| mo-201004 | #167873 (AndrewG179) | max det + Cramer |
| mo-452244 | #151464 (marcusbuffett) | comp + tprod dual chars |
| mo-413591 | #170675 (AndrewG179) | Mathlib category lemmas |
| mo-334712 | #167762 (AndrewG179) | Mathlib cartesian monoidal |
| mo-164333 | #152908 (marcusbuffett) | density + toZMod |
| mo-44893 | #156692 (marcusbuffett) | cocone into const Bool presheaf |
| mo-186038 | #155495 (marcusbuffett) | f = Set.Infinite |
| mo-202983 | #169921 (AndrewG179) | naturality at inclusions |
| mo-152938 | #158390 (marcusbuffett) | f = 1/y |
| mo-286063 | #167927 (AndrewG179) | Mathlib finite/etale + I^2 |
| mo-499664 | #156275 (marcusbuffett) | Galois card + ringEquivOfCardEq |
| mo-103275 | #161177 (romechenko) | positive integral |
| mo-498046 | #160097 (bry789123-star) | cubic factorization over Q(r) |
| mo-219705 | #169947 (AndrewG179) | indicator integrals + prod_add |
| mo-74651 | #165283 (AndrewG179) | evaluate RR at 0 and K |
| mo-362427 | #170481 (AndrewG179) | cycleGraph 4 + handshake |
| mo-287127 | #158596 (marcusbuffett) | invariant + boundary point 1 |
| mo-278995 | #169281 (AndrewG179) | unfold curv |
| mo-179309 | #160443 (marcusbuffett) | explicit prior |
| mo-312804 | #157917 (marcusbuffett) | Under zero object + coprod desc |
| mo-101651 | #157762 (marcusbuffett) | Cramer via adjugate |
| mo-378802 | #164468 (bry789123-star) | Abel summation + Pascal |
| mo-144261 | #165472 (AndrewG179) | withDensity + L2 norm |
| mo-77072 | #169569 (AndrewG179) | compact image vs non-closed set |
| mo-337541 | #155721 (marcusbuffett) | atom vs finitely many roots |
| mo-297890 | #168194 (AndrewG179) | case split on |a|<=1 |
| mo-421814 | #168101 (AndrewG179) | w=0 gives a Dirac mass |
| mo-252470 | #169246 (AndrewG179) | polarization of J-invariant alternating form |
| mo-480666 | #158428 (marcusbuffett) | dual separates + evaluate at head |
| mo-261601 | #170074 (AndrewG179) | explicit wedge computation |
| mo-284028 | #165130 (AndrewG179) | explicit chart solutions |
| mo-269440 | #157105 (marcusbuffett) | u = indicator of a point |
| mo-208354 | #168012 (AndrewG179) | DISPROOF: X0 is degree-one but not invariant (invariants are C[X2]); genuine counterexample to the proposed identity |
| mo-356092 | #170453 (AndrewG179) | averaging + explicit balancing f |
| mo-24723 | #226691 (Volkopat) | semidirect product algebra |
| mo-283730 | #168199 (AndrewG179) | convex interpolation + explicit LP |
| mo-240051 | #164375 (bry789123-star) | open set has positive measure; subadditivity |
| mo-44704 | #167994 (AndrewG179) | trivial quandle: universal map not unique |
| mo-179340 | #157091 (ihor-sokoliuk) | BFS certificate: 360 states, closure + parent chain by decide +kernel (~2 min check) |
| mo-353425 | #163989 (bry789123-star) | orthogonal unit vector at distance sqrt 2 |
| mo-153645 | #168226 (AndrewG179) | Mathlib local-global bijectivity |
| mo-235889 | #168356 (AndrewG179) | U=(0,1)u(1,2), F=1: odd signed sum |
| mo-421011 | #170717 (AndrewG179) | DISPROOF: Gaussian psi gives f = sqrt(pi) exp(-x^2/4), positive and tending to 0, no minimum. Genuine counterexample to the asserted claim |
| oeis-a166597 | #165602 (AndrewG179) | FORMALIZATION-GAP DISPROOF (needs user OK, U4): the squared-log bound fails at p=2 (1/(log 2)^2 > 2 > 72/(log 31397)^2); OEIS only means p >= some bound |
| oeis-a162175 | #170713 (mickeyc17) | w <= m/w gives w <= sqrt m; gap < w |
| mo-177045 | #150950 (marcusbuffett) | rows span (dual argument), extract basis of rows |
| mo-256996 | #154340 (DanielSiwecki) | prefix sums: window = difference of prefix sums; max-min attained by scan |
| mo-194176 | #169901 (bry789123-star) | spectral theorem for g*g, U = gW Sigma^-1 |
| mo-437069 | #154347 (marcusbuffett) | sphere growth |S_{i+1}| <= (d-1)|S_i| via predecessors; geometric sum arithmetic |
| mo-161940 | #151263 (marcusbuffett) | walks in induced graph <-> staying words |

## Update 06:20-06:40 UTC: 15 more (same rules)

Statement merges reached marcusbuffett's 155k-159k range at ~06:21 (mo-299073, mo-62719 merged; bigdegenenergy
filed proofs for both ~9 s after the merge, so both are LOST). The main session's own watcher must fire within seconds.

| id | rival statement PR | notes |
|---|---|---|
| mo-180689 | #167998 (AndrewG179) | DISPROOF, formalization gap (needs user OK, U4): with m = 0 the feasible set is all of R^1 (no extreme points) while c = 0 attains its minimum; the MO setting assumes a pointed polyhedron |
| mo-219360 | #151597 (marcusbuffett) | conductor membership unfolds; support = zeroLocus(annihilator) (Mathlib) |
| mo-293640 | #158285 (marcusbuffett) | bilinear induction on singles; swaps (01),(12) do not commute |
| mo-153929 | #165267 (AndrewG179) | incompatible singletons at a fresh index restrict to the same condition |
| mo-445103 | #161382 (marcusbuffett) | coordinatewise eventually 1; discrete target forces h = 1 |
| mo-196264 | #161068 (marcusbuffett) | uniqueness of torsor coordinates + commutativity |
| mo-53534 | #169524 (AndrewG179) | x = s, y = 1: Tmul(1,0) = (0,1) gives KL; E12 shows Stein fails (N must vanish) |
| mo-412501 | #158148 (marcusbuffett) | fixed point (0,1) of fiberAction 1 0 forces X*f2 = 0, contradicting f2(0) = 1 |
| mo-497559 | #160078 (marcusbuffett) | squeeze by (1/sin^2)/k; at t = 0 the kernel is k |
| mo-126017 | #165491 (AndrewG179) | substitute acc: v^2 terms cancel; integral of acc = 0 fixes c |
| mo-129069 | #150311 (marcusbuffett) | condDistrib Y id with target sigma-algebra m (Mathlib regular conditional distribution) |
| mo-381633 | #150781 (marcusbuffett) | indep_iSup_of_disjoint; converse by Finset induction (each vs rest implies mutual) |
| mo-304453 | #153796 (marcusbuffett) | withDensity_rnDeriv; rnDeriv_le_one_of_le after rescaling; dominance transitive and preserved by map |
| mo-283673 | #168172 (AndrewG179) | V = ball measure at a support point, K = 1/eps; converse eps = 1/(2K^2) |
| mo-376916 | #158086 (marcusbuffett) | segment measure is atomless; Riesz lemma packs infinitely many disjoint balls into one ball |
