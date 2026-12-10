# STATUS h6c2 (helper; ids i%3==1 of mo_free_unflagged.json + parent priority list)

## Proofs pushed
- mo-301340: accepted (12 s), lease 6d9f5e71-810e-4504-add4-908934d671d1. Older rival PRs #136699, #121515 open (desk still free).
- mo-441037: disproof accepted (15 s). Caveat: caa1982 open PR #120947 (29 Nov) with same title; check before filing.

## Parent priority list (witness searches, none found)
- mo-406938: no a^b+b^c+c^a=d^e with a,b,c<80; nor one var <4000 and others <25. Skip.
- mo-368284: no odd n<1e8 (verified run). Skip.
- mo-26720: no solution with all prime powers <=1e14 (pairs of close prime powers enumerated). Skip.
- mo-313312: no p=1 mod 4 below 6e5 (verified); 6e5..2.5e6 running.
- mo-375295: no c<=2e5. Skip.
- mo-245688: no y1,y2 from (m,n)<60 parametrization. Skip.
- mo-450483: none with a,b,t<=150. Skip.
- mo-511399: max 5 x values: (1,2,53) x=1,8,12,25,840 (none more to 3e8); no triple with a_i<=240 and 6 x<=2e5. Skip.

## Triage of my slice (534 ids, 4 agents): almost all research-level
- mo-351457: proof built and accepted locally (70 s), but desk says statement_under_review (flagged) and 7 rival PRs: NOT pushed (copy kept in session only).
- false as formalized: mo-260884 (header says negative; hard counterexample).

## Rival statement-only PR watch (created 3-7 Dec)
- First 15 statement-only ids (PRs 185813/185888 etc.): all research-level, no proofs.

## oeis-a333886 (assignment 03:10, dropped at 03:15 for the arXiv pool)
- Formalized count (equivalence closure of independent row/col perms on symmetric matrices) matches g.f. for n<=6: a = 1,1,5,12,33,74,163. No disproof in sight; a proof needs an all-n orbit count (infeasible in 2 h).

## arXiv batch5 lines 35..67 (33 ids)
- PROVABLE AS WRITTEN but already taken: arxiv-2410.22037 (identities; bigdegenenergy proof PR #242810 pending), arxiv-2606.01764 (elementary lemmas; desk says reported_solved_elsewhere, bigdegenenergy #241818).
- Checked numerically, true but open: arxiv-2606.27606 (C <= 2AE3; ratio -> 1 from below along n^-1.5, max 0.989 at N=2000), arxiv-2506.03620 (bounds hold for 3<=a<60, b<400).
- arxiv-2611.31067: holds at L=2 trivially; general L open.
- All others: open conjectures / deep theorems (2401.00270, 2402.17255, 2404.04085, 2406.19715, 2407.20217, 2409.16778, 2501.02639, 2502.10147, 2503.20550, 2504.12293, 2505.13639, 2507.05243, 2509.02841, 2510.00020, 2511.05603, 2601.10584, 2603.00007, 2604.00822, 2605.04792, 2607.26687, 2608.17378, 2609.06822, 2609.17879, 2609.36377, 2610.22875, 2610.37334, 2611.04690, 2611.17706).
- No formalization-gap falsities or trivially-true-as-formalized ids found.

## OEIS batch oe07 (70 ids)
- Desk: 64 free, 1 othersWorking (a108069), 1 proof_pending, 1 already_solved, 3 reported_solved_elsewhere.
- No id provable as written within ~2 h: all are open conjectures over infinite ranges (digit-of-3^k / 2^k families a131613-a131629, a102483, a117971, a120275; greedy-sequence permutation claims a109890, a110434, a110772, a118201, a118202, a119018, a121861, a123483, a128280, a131389, a131393, a131394; Goldbach/semiprime/twin-prime type a100593, a107926, a116997, a126193; finiteness claims a114887, a114888, a116086, a117896, a121716, a124648; deep results a110312, a120221, a121510, a124003, a127081, a128378-a128380, a105887, a122535, a109089, a111181).
- No formalization-gap falsities spotted. Note: a100593 uses sSup of {m | ways m = 0}; if that set were infinite sSup = 0, so the statement is equivalent to the open claim that every m > 33 is a sum of two semiprimes.

## OEIS oe12 + oe13 (140 ids) - stopped at 04:10 for the step pool
- No provable-as-written id found. oeis-a298674 (identity, true; count of n with t|n, s|n+h depends only on gcd(t,s)|h) was provable but already has 3 rival proof PRs (#243114/5/7, 02:23).
- Numerically true, open: a290281 (k<2e5), a280693 (n<2e4). a261986 is a designed disproof target (Clift's m=30958077) but needs exact addition-chain lower bounds: infeasible.

## Reduction steps slice3 (i%4==2, 42 steps)
- Desk: 34 free, 3 proof_pending, 3 reported_solved_elsewhere, 1 not_found_or_solved.
- None feasible within 90 min:
  - oeis-a113890.R1.H1: needs primes 8...8p with k up to 977 digits; n=36 (p=151) and n=96 (p=503) have no k < 3000.
  - oeis-a238506.R1.H1, oeis-a372648.R1.H1, oeis-a283450.R1.H1, oeis-a257926.R1.H1: need primality certificates of 100+ digit numbers.
  - OeisA120424.conjecture2.R1.H1: FALSE as written (M = 14 needs 14 < n <= 14).
  - oeis-a217157.R1.H4: HasRepeatedDigit means ADJACENT equal digits, so no pigeonhole shortcut; open.
  - Green14.W_3_18.R2.H3: the W(3,18) upper bound itself (SAT-scale).
  - The rest: open tails, huge ranges (Goldbach to 4e18, n <= 250000 lcm-free sets, 2.2e12), or research-level.

## closable/slice3 (i%4==2, 15 reductions) - none fully feasible
- Each has at least one infeasible open step: itp-gaussian (information theory), a100351 (open tails), Green75 H2 (open), a063108 H1/H2 (1e19..9^20 ranges), a379298 (infinite), A237720 (infinite), Green14 W_3_15 (SAT-scale), Erdos647 R2.H3 (window up to 720720 t), mo-191889 H3 (huge box), a325480 H2/H3 (maximality for all m: Sylvester-Schur-type theory), Erdos141 eleven (11 consecutive primes in AP: unknown), a338423 (ray-edge counts to n=642), a273045 (open), a088647 H4 (9e13 values).

## Counterexample hunt oe63/oe64 (margins recorded; no hits)
- a246914 (Krizek), a254576: no counterexample for primes p < 5e6.
- a309027: no non-prime prime power 12c^2+4c+3 for |c| <= 3e6.
- a308324: no new collision m^k - m (odd primes m < 2e4, values < 1e40).
- a265482: 16^k-4^k-1 is prime for odd k < 400 only at k = 1,5,9,19,25,177,317 (none 7 mod 8).
- a297844: no counterexample for m < 3e5.
- a302092: Bell primes n = 2,3,7,13,42,55: reversals prime only for n = 2,3.
- a249902: 2n-1,2n,2n+1 forces 3 | n (n >= 3), so n = 3^a; any witness is a huge prime: no Lean-checkable disproof.
- a306431 (Giuga) / a268000 (Agoh-Giuga) / a282410 / a243050: famous open; skipped.
- Most other ids are "for every prime p there is a small k" statements whose representation counts grow (no margin).

## Counterexample hunt oe71-oe74 (280 ids; no hits)
- Nearly all are Zhi-Wei Sun representation conjectures ("every n > N has x+y=n with ... prime") whose counts grow; not worth hunting.
- Mersenne family a176547, a176549, a217494-a217501, a217620, a217621, a221902, a221903 ("f(n) prime => 2^f(n)-1 composite", f = 2n^2+bn+c): checked every known Mersenne exponent (51 + M136279841) against each quadratic: only hits are n=0 (excluded by 1 <= n in a221902/a221903) and n=2 for a221902 (31, explicitly excluded). No disproof.
- a187785 (n = x + T(t), 6x-1 and 6x+1 prime): margin small (min count 1 near 3e5, 3 near 1e6, 4 near 2e6) but no zero beyond the listed 76106 up to n = 1e8.

## Counterexample hunt oe75-oe80 (420 ids; no hits)
- Again dominated by Sun-style representation conjectures (growing counts) and Cramer/Firoozbakht-type gap claims (a275235, a263023, a246781/2/810, a262061: verified far beyond reach elsewhere).
- Mersenne family a243888-a243891, a243957, a243958 (f = 2n^2+bn+c): no known Mersenne exponent equals an admissible f(n) beyond the excluded ones.
- a253628 (psi(n) mod n = 1 iff n prime; reduces to squarefree n with prod(p+1) = 1 mod n): no composite up to 1.5e9.
- a252865 (consecutive prime terms only at n in {2,10,38,50,56}): simulated 3e5 terms, hits exactly 10, 38, 50, 56 (plus 2).
- a272617 needs n = 1 mod 3 and any witness is a 1000+-digit prime (not Lean-checkable); a246133, a263429 (Wolstenholme-type) skipped.

## Counterexample hunt oe81-oe87 (446 ids; no hits so far)
- 311 are infinitude claims and 89 are asymptotics (Tendsto / IsEquivalent): not refutable by a finite witness.
- a401378 (square n with consecutive prime factors => coprime part of sigma(n) has >= 2 prime factors): no counterexample for intervals of 2-4 consecutive primes below 80 with exponents 2..8.
- a392775 (Sun: least modulus m(c,n) prime for c = +-3 mod 8, n >= |c|): no composite m for c = +-3, +-5, +-11, +-13 with n <= 300 (c = 3, -3 also to 1600); deep run to n = 8000 for c in {+-3,+-5,+-11,+-13,+-19} in progress.

## Deep runs (3 thinnest margins), started 03:52 UTC
- a187785 segmented search n in [1e8, 3e9] (already clean to 1e8).
- a253628 segmented search n in [1.5e9, 2e10] (already clean to 1.5e9).
- a392775 n <= 8000 for 10 values of c.

## On-main batch (main 04:55): 11 ids, none feasible in ~30 min (all leases released at once)
- mo-286136: free; open cardinal-function question (cellular-Lindelof first-countable T2 => |X| <= c). Skip.
- mo-320326: proof_pending. Skip.
- mo-433746: already_solved. Skip.
- mo-392059: free; needs a reflexive closed operator algebra with no finite-codim closed maximal left ideals (research; finite-dim witnesses fail, B(H) not reflexive). Skip.
- mo-407685: free; mean of arg zeta(1/2+it) -> 0 needs Littlewood's S1(T) bound (no Mathlib support). Skip.
- mo-378752: proof_pending. Skip.
- mo-441151: reported_solved_elsewhere. Skip.
- mo-515627: free; requires constructing polynomial-time register programs for TSP recovery (very long). Skip.
- arxiv-2210.06768: free; irrationality of the Euler-Gompertz constant (famous open). Skip.
- mo-449019: free; Liouville rigidity for locally Lipschitz Lorentz maps (research). Skip.
- mo-184209: free; Erdos-Ulam rational distance density (famous open). Skip.

## Older rival statement-only PRs (3-7 Dec, 223 statement files triaged)
- mo-466361 (statement PR #187512, harryxo, open): PROOF prebuilt and accepted against their exact file (13.5 s); staged pairs/mo-466361/{proof.lean, rival_statement.lean, meta.json}.
- oeis-a245713 (#187828): provable (injective order-compatible encoding) but a second open PR #200370 "[batch] 2 files: oeis-a245713" exists: skipped.
- All other statement-only files: research-level or open (closest: mo-390297 no counterexample to m=8; mo-393231 hinges on RH).

## Priority counterexample hunt (main 05:25)
- arxiv-2001.06995 (strong Novak, symmetric disjoint orbit representatives): holds for EVERY cyclic STS(v) difference family with v <= 43 (2, 4, 32, 240, 2048, 28480, 395648 families for v = 7..43). No counterexample; lease released (too_hard).
- mo-514678 (permutation of {-N..N} with a_i^2 - 4 a_(i-1) a_(i+1) square): backtracking finds solutions for every N <= 14 in < 1 s, so no counterexample; a general construction looks research-level. Lease released.
- Deep runs: a253628 clean to 1e11 (finished); a187785 running to 3e10.
- arxiv-2509.13432 (Faber Problem 6.6): every connected Cayley digraph of out-degree 2 on groups of order 3..12 (cyclic, dihedral, C2^k, C2xC4, C3xC3, Q8, A4, C2xC6) has a 1-factorization with a sharply transitive word set containing [], [0], [1]. Non-Cayley vertex-transitive digraphs not covered. No counterexample; lease released.
- a187785 deep run finished: no exception in [3e9, 3e10] (clean to 3e10 overall beyond 76106).
- a392775 deep run finished: m(c,n) prime for all n <= 8000 (n >= |c|), c in {+-3,+-5,+-11,+-13,+-19}.

## Old rival statement-only PRs, sub-window 2026-12-02 12:00-17:59 UTC
- Open PRs listed: 477 (12 half-hour slices). Single-id titles, allowed authors, not excluded: 127 candidates.
- Statement-only test (statements/ID.lean 200 in PR head, proofs/ID.lean 404, not on main): 1 (mo-352189, PR #184804, aysms).
- mo-352189: exhaustion of a smooth manifold by open n-cells implies diffeomorphic to R^n, all n (n = 4 open; n != 4 needs h-cobordism-level theory). Rated 0. Not built.
- Rated 7+: 0. Staged: 0.

## AndrewG179 1 Dec statement-only PRs (main 06:40 list of 10)
- Staged proofs (all own, check.sh accepted, overlap OK; statements not on main): mo-226510 (#167924), mo-122340 (#168038), mo-90860 (#169581), mo-409099 (#168247), mo-237879 (#170016), mo-271096 (#169271), mo-220233 (#166067), mo-246829 (#165595), mo-446913 (#167734).
- mo-466125 (#168453): NOT built. As written it looks false only through a formalization gap: V = span{det} on O(2) (k = 1) is stable, irreducible, continuous and right-invariant under the det-1 block subgroup, but no nonzero multiple of det is right-invariant under the full block group. The intended question (SO(n) / Grassmannian spherical vectors) is not refuted by this; reported only.
