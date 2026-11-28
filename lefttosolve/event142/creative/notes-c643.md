# c643 notes: Erdős 643 (ii), steps R1.H2 (A) and R3.H2 (B)

Session 28 Nov 2026, about 2 h used of a 3.5 h box. All Lean written from scratch; no rival proof file opened.

## Outcome in one paragraph
Neither (A) nor (B) is provable in one session: both need the full published proofs (about 14 and 30 pages
of hard combinatorics). (A) was skipped as instructed (exact-title rival proof PR). For (B) I delivered what is
honestly provable today: a sub-reduction of R3.H2 that mirrors the two papers and splits off the routine
double-counting half of Zhang's argument as its own step, plus an accepted proof of that step.

| file | id | local verdict |
|---|---|---|
| event142/Erdos643.erdos_643.parts.ii.R3.H2.R1.lean | reduction R3.H2.R1 (H1, H2, H3) | check.sh accepted (95 s) |
| event142/Erdos643.erdos_643.parts.ii.R3.H2.R1.H1.lean (also snipes/, creative/) | step R3.H2.R1.H1 | check.sh accepted (95 s) |

Markers written (both EMPTY, same convention as the other own reduction + proof pairs in event142):
READY-Erdos643.erdos_643.parts.ii.R3.H2.R1.txt and READY-Erdos643.erdos_643.parts.ii.R3.H2.R1.H1.txt.
Dependency chain for filing: R3 (PR 40718, pending) -> R3.H2.R1 (new, not filed) -> R3.H2.R1.H1 (proof).
Neither new file can pass CI before R3 is on main; the proof needs R3.H2.R1 on main too.
Expected value: R3.H2 is 34 points, three hypotheses, so about 11 points for H1 (site figure overrides).
overlap_check.py: 0.0 % on both files.

## 1. Rival check (20:45 UTC)
- R1.H2 (A): PR 40530 by DPS0340, opened 19:49:25Z, exact title, still open, no labels. Its verdict could not be
  read from here (repo API blocked for this session; /api/pending shows only the author's latest 40). The site
  page still listed the step as open at 34 points at 20:47Z. Per instructions: (A) not attempted.
- R3.H2 (B) and R3.H2.R1.*: no rival PR (search on title Erdos643 shows only our 40718 and 41142 under R3).
- Context: R1.H1 (ex(n,3) <= C(n,2) for all n) is already proved on main by another account (510,924 bytes,
  just under the 512 KiB limit). Open rival PRs 17305 and 16483 (peyton-thalman, about 19 h old) sit on the
  sub-steps R1.H2.R1.H1.R1.H1 and .H3.
- Risk for the whole R3 subtree: if R1.H2 gets a merged proof, parts.ii closes through R1.

## 2. The two papers
### arXiv:2610.34038, L. Zhang, Extremal 3-uniform hypergraphs without generalized 4-cycles (17 pages)
Theorem 1.3: every C4^3-free 3-graph has 2|E| <= |shadow| + |D(H)|, hence f_3(n) <= C(n,2) for ALL n
(sharp for n = 1, 5 mod 20 by Steiner systems S(2,5,n) with every block replaced by K_5^3).
Tools: a local charge C(E) per edge and discharging. No delta-systems, no stability, no induction.
- Sec. 2: common links CN(x,y) are intersecting graphs, so stars or triangles. Charge
  C(E) = sum over pairs p in E of 1/d(p) + sum over roots q for which E is a wing of 1/(2|E(CN(q))|).
  Identity (2.1): sum_E C(E) = |shadow| + |D(H)|. C(E) = Phi(K_E) for a tagged tripartite graph K_E.
  Lemmas 2.1-2.6: monotonicity of Phi, the switch-free case (Phi >= 2 + 1/(M+1)), structure of switches.
- Sec. 3: local estimates, Lemmas 3.1-3.7; Lemma 3.4 is a ten-row case table. Result: C(E) > 23/12 always,
  and C(E) < 2 forces one precise local structure (Remark 3.6: infimum 23/12 is attained in the limit).
- Sec. 4: transfer. Each deficient edge is assigned to a receiver (type A or B); Lemma 4.1 shows the receiver's
  surplus pays all deficits assigned to it. Summing gives sum_E (C(E) - 2) >= 0.
### arXiv:2609.37744, Huang, Ma, Yang, Extremal hypergraphs without generalized 4-cycles (about 30 pages)
Theorem 1.2: f_r(n) = C(n-1,r-1) + floor((n-1)/r) for r >= 4, n large; Theorem 1.3 stability.
Tools: intersecting-family structure (EKR, Hilton-Milner, Frankl covering-number bound), a potential-function
deletion argument, projection to a bipartite 3-graph, Baranyai decomposition, Furedi / Pikhurko-Verstraete
graph deletion lemmas, a double count of Berge paths.
- Lemma 2.1 (Sec. 4, about 4 pages): delete 4 n^(r-1-delta) edges so that every CN(x,y) is a star.
- Lemma 2.2 (Sec. 5 and 6, about 18 pages): the local star centres agree on almost all pairs.
- Sec. 3: Lemmas 3.1-3.3 (star deficit, m <= n log n), then Theorems 1.2 and 1.3.
- The asymptotic bound (21), |G| <= (1+o(1)) C(n,r-1), needs "only" Lemma 2.1, Lemma 5.4 (the projection is a
  good bipartite 3-graph), Lemma 5.5 (balanced decomposition of the (r-2)-sets via Baranyai and Frankl's
  Theorem 5.7) and inequality (18) of the deletion Lemma 5.2 (all of Sec. 6). The exact form with error + n
  needed for (A) needs everything, including Lemma 2.2 and Lemma 3.3.

## 3. Feasibility decision (taken at about 60 min)
- (B) needs t = 3 as well. For t = 3 the asymptotic statement is as hard as the exact one: lim f_3(n)/C(n,2) = 1
  is attained both by stars and by Steiner-system constructions, so no stability shortcut exists and the only
  known proof is Zhang's discharging. A rival needed 511 KB of Lean for it.
- For t >= 4 even the (1+o(1)) bound was open from 1984 to 2026; shortest route is listed in section 6.
- Size: the t = 3 half alone fills the 512 KiB file limit, so R3.H2 can never be closed by ONE proof file.
  A sub-reduction of R3.H2 is structurally necessary for anybody. That is the reduction delivered here.
- (A) needs error O(n^(r-2)) below C(n,r-1), i.e. stability plus the deficit lemma: the whole HMY paper.

## 4. The creative observations, tested
- Private (r-1)-subsets: peeling edges with a private subset reduces |F| <= C(n,r-1) to the statement
  |G| <= |shadow G| for the 2-core G (every (r-1)-subset of every edge of G in at least two edges of G).
  This is exactly the Hall-critical case of the shadow conjecture, so peeling alone gains nothing.
- Links of disjoint (r-1)-sets share at most one vertex: true (N(S) and N(S') are disjoint from S and S').
  Counting with it (Kovari-Sos-Turan style, with or without EKR for the common links) only gives n^(r-1/2).
- Katona's intersecting shadow theorem covers intersecting families only; the forbidden configuration is
  invisible around a single edge (all sets meeting a fixed r-set in r-1 points form an intersecting family),
  so the whole difficulty is the interplay with disjoint pairs.
- Conjecture |F| <= |shadow F| for every family without repeated disjoint union:
  * r = 3, n = 6: exhaustive over all 2^20 families, maximum of |F| - |shadow| over nonempty F is 0.
  * annealing with clique-seeded restarts, 45 s each: r = 3 (n = 7, 8, 9, 11), r = 4 (n = 8, 9, 10),
    r = 5 (n = 10, 11): best value found is 0, attained by K_(2r-1)^r. No counterexample, but this is weak
    evidence only.
  * equality cases: vertex-disjoint copies of K_(2r-1)^r; for r = 3 also K_5^3-decompositions of any graph.
    For r >= 4 the design analogue (blocks of size 2r-1 from S(r-1, 2r-1, n)) is NOT free of the configuration
    (two blocks sharing two points give one), consistent with HMY.
  * For r = 3 Zhang's theorem does not imply it (2|E| <= |shadow| + |D| and |D| can exceed |shadow|).
  No proof idea beyond the literature; I do not consider it a realistic shortcut.
- Equivalent form used throughout: the family is free iff for no 1 <= a <= r-1 there are pairwise disjoint
  X1, X2 (a-sets) and Y1, Y2 ((r-a)-sets) with all four unions Xi + Yj in F.

## 5. What was delivered (paper proof of the step)
Reduction R3.H2.R1, statement of the charge exactly as in Zhang, written with ordered pairs:
  C(E) = sum_{p in E, |p| = 2} 1/d(p) + sum_{x in E, y notin E, (E - x) + y in H} 1/(2 w(x,y)),
  d(p) = #{e in H : p in e}, w(x,y) = #{e in H : x in e, y notin e, (e - x) + y in H} = |E(CN(x,y))|.
- H1 (ours, proved): for every family H on Fin n, sum_E C(E) <= 2 C(n,2).
  Proof: swap sums. A pair p gives d(p) * (1/d(p)) <= 1; there are C(n,2) pairs. An ordered pair (x,y) gives
  w(x,y) * 1/(2 w(x,y)) <= 1/2 and 0 if x = y; there are n(n-1) ordered pairs of distinct points.
  Lean: Finset.sum_comm' for the pair part, Finset.sum_comm twice plus Finset.sum_ite for the wing part,
  Nat.cast_choose_two at the end. 113 lines, helpers chg643_*.
- H2 (open core, t = 3): H 3-uniform without repeated disjoint union implies 2|H| <= sum_E C(E).
  This is Zhang's "average charge at least two" (Sections 2-4 of the paper).
- H3 (open core, t >= 4): the asymptotic bound itself (HMY, inequality (21)).
- main: H1 and H2 give |H| <= C(n,2) for every admissible family, so ex(n,3) <= C(n,2); t >= 4 is H3.
Sanity checks of the Lean form of the charge (py/charge_check.py, charge_check2.py in the scratch dir):
K_5^3 gives total 20 = 2|H|; AG(2,5) design (300 triples on 25 points) gives exactly 600 = 2|H| = 2 C(25,2);
the example H_10 of Remark 3.6 reproduces min C(E) = 527/264 as printed in the paper; 3,400 random free
families on 6 to 12 points: no violation of H1 or H2 (minimum average charge 65/29).

## 6. Lemma lists for a later attempt
### H2 = R3.H2.R1.H2 (Zhang core), shortest route = the paper
1. routine: free iff every common link graph is intersecting; intersecting graph = star or triangle.
2. routine but long: tagged tripartite graph K_E and C(E) = Phi(K_E) (2.2).
3. routine arithmetic: Lemma 2.1, identities (2.3), (2.4), Lemma 3.1, (3.3), (3.4).
4. medium: Lemma 2.2 (no switch: complete each ordinary pair, at most three complete bipartite pieces).
5. medium to hard: Lemmas 2.3-2.6 (switch structure, labels, six-cycle, pruning to two switches per part).
6. hard, long case analysis: Lemma 3.2 (two or three active pairs), 3.3 (none), 3.4 (one; ten cases).
7. medium: Lemma 3.5 (C(E) > 23/12 and the unique deficient structure), Lemma 3.7.
8. hard: Lemma 4.1 (type A and type B receivers, order-independent restoration of sources).
Size estimate from the rival's file: 300-500 KB of Lean. Days, not hours.
### H3 = R3.H2.R1.H3 (t >= 4, asymptotic), shortest route = HMY up to (21)
1. medium: intersecting-family tools: EKR (Mathlib has Finset.erdos_ko_rado), Hilton-Milner, Frankl's bound
   for covering number 3 (Theorem 4.3), Lemma 4.4, Lemma 4.5. None except EKR is in Mathlib.
2. hard: Lemma 2.1 via the potential g(G) and Claims 4.6-4.9.
3. medium: Lemma 5.4 (projection to H(A,[n]) is good).
4. hard: Lemma 5.5 (Baranyai decomposition; Baranyai's theorem is not in Mathlib) and Frankl Theorem 5.7.
5. very hard: deletion Lemma 5.2, inequality (18) (Section 6: Lemmas 6.3, 6.9, 6.10, 6.11).
6. routine: summation giving (21).
A proof avoiding Baranyai would need a new idea; I found none.

## 7. If someone resumes
- Do not retry (A) or a one-file proof of (B).
- Check that R3 (PR 40718) merged; then file R3.H2.R1, then its H1 proof (files above, both locally accepted).
- Possible further honest split, low value (about 5 points per step): reduce R3.H2.R1.H2 into
  "edges that are wings of no triangular common link have C(E) >= 2" (Lemma 2.2) and the transfer part.
- Scripts kept in creative/c643-py (hall2.py, exact36.py: shadow conjecture; charge_check*.py: charge statements).
  Scratch (ephemeral): /root/oma/.oma/scratch-c643 (papers as text, logs).
