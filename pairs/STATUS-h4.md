CHOSEN IDS (hard-target job, 03:15 UTC): mo-268590, mo-446506, mo-303500
# Helper h4 status (snipe job, keys from lefttosolve/push/snipe_assign.json)

- oeis-a145819 (#238649): SKIP, open proof PR #115570 (marcusbuffett, title oeis-a145819).
- mo-137395 (#236299): DEAD, mo-137395 is not in the site's MO catalog (data/extra3.json.gz); rival statement fails lint ("not a problem waiting for a statement"), cannot merge. Provable if it ever lints.
- mo-139401 (#236265): DEAD, same lint failure (id not in catalog).
- mo-136671 (#236235): DEAD, same lint failure (id not in catalog).
- mo-162695 (#236234): DEAD, same lint failure (id not in catalog). A full proof was built and compiles (not pushed, lint blocks it).
- mo-7097 (#224268): PUSHED pairs/mo-7097 (DISPROOF, accepted locally). Genuine counterexample: D3 with rotation subgroup.
- oeis-a176898 (#187826): SKIP, Sun's congruence for all primes p > 3: open, infeasible.
DONE (h4 list finished 02:45 UTC); now working on key h6 from its end backwards.
## h6 list, from the end (rival statements in #225914 and #228955; all 12 pass lint)
- mo-386516: SKIP, needs atomless complete Boolean algebras with a rigid complete embedding (research construction).
- mo-381139: SKIP, needs Topology.CWComplex structures and non-CW covering spaces (no Mathlib support).
- mo-181336: SKIP, zig-zag product expander iteration with an eigenvalue limit (research).
- mo-178695: SKIP, C*-correspondences / Hilbert modules (no Mathlib support).
- mo-166286: SKIP, monogenity search in number fields (Algebra.adjoin over rings of integers; deep).
- mo-160695: SKIP, point counts of Fermat-type mapping spaces over finite fields (deep).
- mo-154533: SKIP, Mellin-Barnes inversion limit (analytic, deep).
- mo-151590: SKIP, hypercovers of schemes (no Mathlib support).
- mo-431089: SKIP, Tricomi U twisted convolution on L^2 (deep analysis).
- mo-425441: SKIP, BV harmonic-analysis estimate (deep).
- mo-418244: SKIP, decomposability of dense-tail injective rays in the plane (continuum theory; no complete proof at hand).
- mo-370703: SKIP, recursive-closure permutation groups (research).
h6 list exhausted from the end: nothing provable in the time budget. Need more ids.
## Erdős variants job (02:30 UTC)
- Erdos694.carmichael: SKIP, it is Carmichael's totient conjecture (open; the variant asks for n>0 with a unique totient preimage).
- Erdos125.positive_upper_density: SKIP, open. erdosproblems.com/125 (edited 30 Mar 2026): lower density is 0 (DeepMind), lower density <= 0.696 and |C∩[1,x]| >> x^0.9777 (Hasler-Melfi); no result on the upper density.
- Erdos125.zero_density: SKIP, open (needs upper density 0; unknown, see above).
- Erdos125.zero_lower_positive_upper_density: SKIP, open (lower = 0 is known, but positive upper density is unknown).
- Erdos205.odd_counterexamples: SKIP, open (the catalog says so; the known constructions are divisible by large powers of 2).
- mo-203989 (#243093): staged DISPROOF (class C1 gives A.D' = 1 = c1[A]), but rival proof PRs #243057 and #243067 already exist: file only if both fail.
## Snipe job 2 (#243093, #243207), 03:05 UTC
- mo-130339: SKIP, smooth proper schemes over Z_p and Kähler differentials of global sections (Hodge theory; not doable in Mathlib in 1.5 h).
- mo-231953: SKIP, germs of smooth functions on manifolds (deep differential topology).
- mo-248196: SKIP, supersingular reduction and Galois irreducibility of E[p] over number fields (deep).
- mo-392414: SKIP, rival proof PRs already open (#243080 bigdegenenergy, #243263 Interne52105110).
- mo-489897: SKIP, rival proof PRs already open (#243088 bigdegenenergy, #243232 Interne52105110).
- mo-160992: SKIP, maximal Cohen-Macaulay lattices over k[[t^3,t^4]] with endomorphism rings (heavy commutative algebra).
- mo-366259: SKIP, rival proof PRs already open (#157010, #243165, #243220).
- mo-395384: SKIP, homeomorphism CP^{n+m+1} -> join-type quotient (point-set topology of projective spaces; multi-hour).
- mo-474293: SKIP, rival proof PRs already open (#243164, #243176, #243190).
- oeis-a353063: SKIP, rival proof PRs already open (#243156, #243161, #243178 + batches).
## Hard-target job (03:15-03:45 UTC): no result, leases released
- mo-268590 (palindromic in 4 consecutive bases; disproof = a 4-palindrome): C search found NO number palindromic in bases b..b+3 for all b <= 3000 with 2-4 digits in base b+3, and b <= 200 with 5-6 digits (1.9e10 candidates). Numbers palindromic in 3 consecutive bases form a structured family (one per odd b >= 27, e.g. b=27 N=12223), so the naive count of expected 4-palindromes (about 3 for b <= 1000) does not apply. Rivals have merged reductions (mo-268590.R1, R2, ...).
- mo-446506 (16a+5 = x^2+y^2+z^4): no counterexample for n = 16a+5 <= 4e9. The minimum number of z values that work rises with n (1 below 1e6, 2 below 1e7, 3 below 1e8, 5 below 1e9), so the statement looks true; a proof is research-level.
- mo-303500 (Latin cube transversals): exhaustive for n <= 4 (all cubes have transversals); random composed cubes A(i,B(j,k)) etc.: 20000 of order 5 and 3000 of order 6 all have transversals, found instantly. No counterexample in sight.
### If someone resumes
- mo-268590: search code is in the scratchpad (lost at session end). Idea: parametrize the 3-base family (N palindromic in b+1, b+2, b+3, 3 digits, odd b) and prove algebraically that it is never palindromic in base b, then search only the mixed-digit-count cases (N close to b^3 or b^4).
## arXiv batch3 (67 ids), 03:50-04:50 UTC: nothing staged, no leases held
Desk at ~04:00: 53 free, 7 proof_pending, 6 reported_solved_elsewhere, 1 already_solved.
Provable as written (lemmas from the papers), but already taken:
- arxiv-2412.16340 (Harper-Kennard Lemma 3.1): TRUE in the abstract graded setting, short proof: if y*z = x (or x^2), multiplication by y is injective, surjective in high degrees, then surjective in all degrees via x-periodicity, so y is periodic, a contradiction. Desk proof_pending (#239560 bigdegenenergy, #239593).
- arxiv-2006.10209 (Lee-Nasr-Radcliffe Lemma 4.1, inclusion-exclusion identity): true; desk reported_solved_elsewhere, rival PR #241797.
Counterexample searches (no counterexample):
- arxiv-2605.00573 (Euler-brick Master-Hit exponent-one prime): 1778 Master-Hits with a,b,m,n < 450, all have an exponent-one prime coprime to every canonical value.
Rest of the free ids: open research conjectures (asymptotics, analytic number theory, PDE, C*-algebras, Coxeter groups, random graphs), or claims for all n beyond the paper's verified range (arxiv-1905.05986 caterpillars, proved for k <= 4 and n >= max(22k-11,396); arxiv-2607.23004 t(N), verified N <= 12; arxiv-2610.36179 quivers, verified height <= 3; arxiv-2611.03096 pseudolines; arxiv-2404.02329 least prime in AP, verified to 1e8; arxiv-2503.10504 orthogonal triple of 10x10 Latin squares). Not attempted.
No formalization-gap or trivially-true ids found among those read.
## Closable reductions (closable/slice2.jsonl, 60 reductions), 05:10 UTC: none closable
Triage of every open step: in each reduction at least one step is the open conjecture in disguise, or far beyond any kernel budget. Examples:
- persistence / Riesel / BB(5) / van der Waerden W(3,16), W(3,24) / Goldbach-type / double Mersenne-Wagstaff / elliptic-curve ranks: open or SAT-scale (oeis-a003001.R1, oeis-a187714.R1, oeis-a288477.R1, BusyBeaver.BB_5.R1, Green14.*, OeisA234246, oeis-a109799, oeis-a386928, EllipticCurveRank.*).
- "IsGreatest exceptions" families (oeis-a390380, a396363, a352233, a335360, a317688, a293659, a278834, a254130, a182049, a273003, a095811/a096021 H2, a096017): each H2 is an infinite claim equal to the original conjecture. For a390380, the easy representations (x = floor(sqrt k)) fail when k - floor(sqrt k)^2 ≡ 2 mod 4, and the remaining cases need sum-of-two-squares or divisor arguments.
- oeis-a393024.R1.H3 (33 square shifts hit a higher-power representation, for all q >= 64): an infinite density claim, not elementary.
- Erdos647.R1.H2, Erdos681.R2, Erdos141.R2, Erdos13.R2: the open Erdős core.
- Big finite counts (oeis-a288760 counts of about 1e8, oeis-a261177 permutations for n <= 13, oeis-a146126 a(18) about 1.6e7 arrays, oeis-a376118 terms below 100^12): beyond the 1e9-step kernel budget without a new structural idea.
No leases held.
- arxiv-1805.09126 (#243919): STAGED proof, accepted. Early rivals #243923, #114374.
- mo-339085 (#243919): STAGED proof, accepted. Early rivals #243932, #116223.
- arxiv-1810.03178 (#243919): STAGED proof, accepted. Early rivals #243930, #114932. Not attempted: arxiv-1806.10184 (Hausdorff dimension of the mean-median limit graph, research), mo-368289 (operator restriction with C/K density, research).
- CORRECTION 04:15 UTC: the statements of arxiv-1805.09126, arxiv-1810.03178 and mo-339085 are already on upstream main (rival PR #243919 duplicates them), and the desk shows rival proofs pending (#243923, #243930, #243932). Our staged proofs are fallbacks only (file one only if that rival proof is rejected).
## Fresh-merge pool (04:15 UTC): all 5 research-level, no lease taken
- arxiv-2502.19998: SKIP, feas 1. Ficarra-Moradi Conjectures A/B (symbolic powers of polymatroidal ideals; regularity via Koszul homology): open research.
- arxiv-2602.04383: SKIP, feas 0. The AT-line conjecture for the SK model (replica symmetry iff AT condition): famous open problem.
- oeis-a099119: SKIP, feas 1. IsGreatest for 20 offsets d needs S(k) != S(k-d) for ALL k beyond the estimate (finiteness of Kempner coincidences); only verified numerically (the OEIS says tested to 1e8).
- mo-381751: SKIP, feas 1. Needs an explicit COMPUTABLE f equal to the exact minimum grid size for every n, with a correctness proof involving faces, colorings and areas. Collinear sets are trivially good (no transverse crossing), so f(n) <= n-1 and the polynomial bound is easy, but the exact minimum and the Computable proof are out of reach.
- mo-515042: SKIP, feas 0. Zariski density of infinite torsion subsets of simple p-divisible formal groups: research (Lang-type statement), no Mathlib theory.
## Prebuild list (old open statement PRs), 04:45 UTC
- arxiv-1908.10766 (#124969): STAGED proof, accepted, feas 9. Early rival #125280 (the author's own proof, filed before the statement merged).
- oeis-a104772 (#161840): SKIP. The rival statement FAILS upstream lint ("must contain exactly one theorem main : ...": binders before the colon), so it cannot merge as is. Provable if fixed (decode(encode n) = n under Goldbach is elementary).
- oeis-a103990 (#102323): SKIP, feas 2. A closed form for an intricate rational recursion over all n (OEIS conjecture).
- mse-1463216 (#112119): SKIP, feas 2. Theta(sqrt n) bounds for an optimal-stopping card game value.
- oeis-a252838 (#128097): SKIP, feas 1. Even assuming the A252837 conjecture, it needs the theorem that primes appear in increasing order in the Yellowstone permutation.
- mo-432716 (#159018): SKIP, feas 2. Existence of a maximum for a sup/inf rod-placement game value (compactness and continuity of measures).
- mo-452736 (#110624), mo-267920 (#156912): PR head ref not found (closed or deleted). mo-463096 (#114473), mo-246819 (#147097), arxiv-2505.21477 (#149668): no statements/<id>.lean in the PR (only data/statements.json edits).
- mo-360516: STAGED proof (onmain), accepted; lease c1cdbe19 held for the filer.
## 44-id onmain pool (05:00-05:50 UTC)
Desk 409: mo-338015, mo-25118, mo-82608, mse-5042058, arxiv-2406.16647 (reported_solved_elsewhere); mo-510247, mo-70610 (proof_pending); arxiv-2303.05723 (statement_under_review).
STAGED: mo-360516 (lease c1cdbe19 held for the filer).
Skipped after reading (no lease held; all released at once):
- mo-514297: open (x^4+3y^4=z^4+t^4 positive; MO answers report searches with none; my search to 1e4 found none).
- mse-3897185: open as stated (no prime (n-1)^n+n to 1500 here, the post's comment says none to 15000; no general proof).
- mo-432432, mo-13444, mo-111422, mse-2045783 (Giuga), mo-476578 (Sun), mo-395035, mo-188826: open number theory.
- mo-346877 (norm-attaining operators into l2^2 dense), mo-320069 (half-transitive polytope), mo-330321, mo-209894, mo-316921, mo-319944, mo-290274, mo-184814, mo-336983, mo-506044, mo-510614, mo-511411, mo-256498, mo-315225, mo-373348, mo-403370, mo-500675, mo-503733: research-level or missing Mathlib theory.
- arxiv-1809.10355, arxiv-2004.08528, arxiv-2110.02175, arxiv-2312.08911, arxiv-2605.04792, arxiv-2608.16086, arxiv-2609.06822, arxiv-2611.29726: the papers' open conjectures.
## Counterexample hunt (05:25 UTC), no leases held
- mo-243917: desk proof_pending. mo-504015: desk reported_solved_elsewhere.
- mo-131233: SKIP. A family of p-1 permutations with pairwise differences bijective is a complete set of MOLS of order p (a projective plane of prime order); "always from the multiplication table" is uniqueness of prime-order planes, a famous open problem. No small counterexample (planes of order <= 11 are unique).
- mo-336352: SKIP. For all n = 3m it needs a divisor-type existence (with a = 1 it needs a divisor = 2 mod 3 of 27m^2+1), in the Erdős–Straus family; no parametric solution found. Not finite-testable as a disproof (existential for each n).
- mo-243741: SKIP. Unbounded multiplicities and dimensions (rank <= 5 does not make the search finite); the bound is the classification theorem itself.
- mo-332985: SKIP. Open hypergraph coloring (a uniform C for all hypergraphs).
- mo-368675: SKIP. Would need a multiperfect number with every exponent >= 2; none in the known lists I checked (e.g. 120 = 2^3*3*5, 2178540 has exponent-1 primes); a proof is open.
- mo-99770: SKIP. Even an n with all extremal girth >= 6 graphs nonbipartite would need a formal extremal-number proof (an exhaustive search over graphs with 20+ vertices): beyond the kernel.
## Counterexample hunt batch 2 (05:45 UTC), no leases held
- arxiv-2607.06434: desk proof_pending.
- mo-475478 (Stanley's e_i(x)e_i(y) positivity): SKIP. Exhaustive check of every lambda for d <= 5 found no negative coefficient (d = 6 run in progress, see below). A disproof would also need uniqueness of the elementary expansion in Lean (fundamental theorem of symmetric polynomials), so it is heavy even if a counterexample appears.
- mo-415994: SKIP, needs a poly-time Turing-machine construction for spanning-tree-count addition of planar graphs (research and TM engineering).
- arxiv-2504.19201: SKIP, a Berge-Fulkerson-type covering of cubic bridgeless graphs by 4 odd-degree subgraphs with <= n/10 degree-3 vertices: research.
- mo-297131: SKIP, Theta(n) permutation covering codes for every fixed k (open for general k; k = 1 is easy via Latin squares, but the statement quantifies over all k).
## SirMacke statement-only PRs (06:05 UTC): nothing staged
- mo-291587 (#236458), mo-289274 (#235697): SKIP, their statement files FAIL upstream lint (wrong imports/namespace, no single theorem main), so they cannot merge as is.
- mo-177767 (#229053): SKIP, an open rival PR titled mo-177767 exists (#120312 lightsmite); also research (a group whose subgroup lattice is twisted self-dual).
- mo-14751 (#228274): SKIP, an open rival PR titled mo-14751 exists (#225997 shubhamphal); also deep algebraic geometry (normal compactifications).
- mo-132497 (#227793): SKIP, existence of a nontrivial similarity solution of a Hilbert-transform ODE (research analysis).
- oeis-a291620 (#227427): SKIP, the inverse-tree conjecture for all i >= 3 (open; infinite).
- mo-475478 follow-up: the d = 6 check did not finish within its 25 min limit (log empty); positivity verified only for d <= 5.
- mo-486875 (#160821): STAGED proof (rated 8). Early rival #160849 (author's own proof, filed before merge).
- mo-179214 (#160767): STAGED proof (rated 7). No rival proof PR.
- mo-293640 (#158285): STAGED proof (rated 7). No rival proof PR.
- mo-187194 (#160827): STAGED proof (rated 8). No rival proof PR.
- mo-225490 (#158819): STAGED proof (rated 8). No rival proof PR.
- mo-373157 (#161804): STAGED proof (rated 8). No rival proof PR.
- mo-332079 (#160684): STAGED proof (rated 7). Also statement-only #226321 by Volkopat (proof targets #160684). No rival proof PR.
- mo-498332 (#156546): STAGED proof (rated 9). Also statement-only #226781 by Volkopat. No rival proof PR.
- mo-337098 (#159868): STAGED proof (rated 8). Also statement-only #226387 by Volkopat. No rival proof PR.
- mo-499466 (#158127): STAGED proof (rated 8). Also statement-only #234273 by Volkopat. No rival proof PR.
- mo-292406 (#161917): STAGED proof (rated 8). No rival proof PR.
- mo-482888 (#164135, bry789123-star): STAGED proof (rated 6, built). check 182 s. Competitor search rate-limited at staging time: re-check before filing.
- mo-301548 (#164152, marcusbuffett): STAGED proof (rated 7). Competitor search rate-limited at staging: re-check before filing.
- mo-237409 (#161814): STAGED proof (rated 8). No rival proof PR.
- mo-301548: competitor re-check: only #164152 (statement) and #228783 (Volkopat, no proofs/ file; later statement PR).
- mo-455424 (#160052): STAGED proof (rated 7). Competitor search rate-limited at staging: re-check before filing.
- mo-352597 (#161947): STAGED proof (rated 7). Competitor search rate-limited at staging: re-check before filing.
- mo-482888: competitor re-check 07:30: only #164135 (statement). Clear.
- mo-292113 (#160013): STAGED proof (rated 7). Competitor search rate-limited at staging: re-check before filing.
- mo-455424: competitor re-check 07:33: only #160052 (statement). Clear.
- mo-361180 (#158923): STAGED proof (rated 7). Competitor search rate-limited at staging: re-check before filing.
- mo-352597: competitor re-check 07:35: only #161947 (statement). Clear.
