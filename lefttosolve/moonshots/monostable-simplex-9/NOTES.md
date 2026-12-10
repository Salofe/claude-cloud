# No monostable simplex in dimension 9 (10 Dec 2026, prize session)

PRIORITY NOTE (10 Dec 02:05 UTC): this is an INDEPENDENT REDISCOVERY, not a first. Rivals had filed the same answer
on the site before us: statement PRs from 8 Dec (udk13 #225762) and a Lean disproof by jsk1004ha (#231499, 9 Dec).
We did not file. Lean parts B and C were stopped unfinished; part A is proved.

Status: computer-assisted proof complete in exact arithmetic (Python, integers only). Lean formalization in
progress (lean/). Site target: physics problem `monostable-homogeneous-simplex-dimension-nine` (posed by
Dawson 1985; open case left by Dawson and Finbow, Monostatic simplexes III, 2001: none for d <= 8, some for
d >= 10). Answer: NO monostable simplex exists in R^9. So monostable d-simplices exist exactly for d >= 10
(the existence side is Dawson's).

## Statement

A d-simplex with vertices v_0..v_d (affinely independent) and centroid G = mean of the vertices. Facet i (opposite
v_i) is stable iff the orthogonal projection of G onto the affine hull of facet i lies in the relative interior
of the facet. Monostable = exactly one stable facet. Claim: for d = 9 there is none.

## Proof

Let lambda_i be the barycentric coordinate functions (affine, lambda_i(v_j) = delta_ij) and g_i = grad lambda_i.
Then sum_i g_i = 0 (because sum_i lambda_i = 1), <g_i, v_j - v_k> = delta_ij - delta_ik, the g_i are pairwise
different and nonzero, and lambda_j(G) = 1/(d+1) for all j.

Lemma 1 (stability criterion). Facet i is stable iff <g_i, g_j> < <g_i, g_i> for every j != i.
Proof. The hyperplane of facet i is {lambda_i = 0}, with normal g_i. The projection of G is
p_i = G - g_i / ((d+1) |g_i|^2), and lambda_j(p_i) = (|g_i|^2 - <g_i, g_j>) / ((d+1) |g_i|^2). The point p_i is in
the relative interior of the facet iff lambda_j(p_i) > 0 for all j != i. (g_i is minus the outward area vector
of facet i up to the common factor 1/(d Vol), so this is the classical "falls towards a larger facet" rule.)

Lemma 2 (tree). If facet i is unstable, pick j(i) != i with <g_i, g_j(i)> >= |g_i|^2. By Cauchy-Schwarz
|g_j(i)| >= |g_i| with equality only if g_j(i) = g_i, which is impossible; so |g_j(i)| > |g_i|. In a simplex with
exactly one stable facet r, the map j is defined on all i != r and strictly increases the norm, so iterating it
from any facet reaches r: j is the parent map of a rooted tree on the d+1 facets with root r. Listing the facets
in a depth-first preorder gives a labelling 0..d with root 0, parent par(i) < i, and par(i) an ancestor-or-self of
i-1. There are Catalan(d) such patterns (4862 for d = 9; 719 up to isomorphism).

Lemma 3 (certificate). Fix a pattern par. Suppose y_1..y_d >= 0 are such that the quadratic form
q_y(x) = sum_{i=1..d} y_i x_i (x_i - x_par(i)) is positive for every nonzero x in R^(d+1) with sum x_i = 0.
Then no vectors g_0..g_d (in any R^m), not all zero, with sum g_i = 0 satisfy <g_i, g_par(i)> >= |g_i|^2 for all
i >= 1. Proof. sum_i y_i (|g_i|^2 - <g_i, g_par(i)>) is the sum over the m coordinates c of q_y applied to the
vector (g_0[c], .., g_d[c]), whose entries sum to 0; so it is > 0. But every term is <= 0.

Computation (d = 9). certs10.json lists, for each of the 4862 preorder patterns on 10 nodes, positive integers
y_1..y_9 (all <= 80). certs.py checks with exact integer arithmetic that the 9x9 integer matrix of 2 q_y in the
coordinates x_1..x_9 (after x_0 = -(x_1+..+x_9)) has all leading principal minors positive (fraction-free
elimination), hence is positive definite (Sylvester). With Lemmas 1-3 this proves the claim.

How the certificates were found: for a pattern, maximize t subject to M PSD (10x10), M 1 = 0, trace M = 1,
M[i, par(i)] - M[i, i] >= t (a small semidefinite program; M is the Gram matrix of the g_i). The optimum t* is
negative for all patterns with 10 nodes (largest t* = -6.84e-4, for the root with two chains of lengths 5 and
4, Conway's double spiral shape); the dual multipliers, rounded to small integers, are the y_i.

## Checks

- Same program for fewer facets: all patterns infeasible for 4..9 facets (d = 3..8), in agreement with Conway-Guy
  and Dawson-Finbow; 1430 preorder patterns on 9 nodes certified exactly (certs9.json).
- 11 facets (d = 10): 110 of the 1842 unlabelled rooted trees are feasible (best t* = +1.64e-3); the solution
  gives an explicit 10-simplex which a direct geometric test (projection of the centroid, barycentric
  coordinates) confirms to be monostable (validate.py). Agrees with Dawson's existence result.
- Lemma 1 tested on 24,000 random simplices (d = 2..10) against the direct geometric definition: no mismatch.
- Literature (10 Dec 2026): Wikipedia "Monostatic polytope" and the site brief list d = 9 as open; no later
  resolution found in a web search. To re-check before any public claim.

## Files

- sdp.py: the semidefinite program per rooted tree (needs cvxpy; `python3 sdp.py 10`).
- certs.py: finds integer certificates and verifies them exactly (`python3 certs.py 10` rewrites certs10.json).
- validate.py: criterion vs direct geometry; monostable 10-simplex from the SDP.
- lean/statement.lean: formal statement for the site (compiles; passes tools/physics_evidence_check.py).
- brief.txt: the site's brief for the problem.

## If someone resumes

- Lean plan: (A) from affine independence get g_i (coordinates of an AffineBasis; linear parts) and prove
  "not stable => exists j != i with <g_i,g_i> <= <g_i,g_j>" by exhibiting the weights
  w_l = (1 - <g_l,g_i>/|g_i|^2)/10; (B) sort facets by decreasing norm and insert them one by one right after
  their parent: this keeps a preorder pattern, so the final pattern is one of the 4862 (closure of the pattern
  tables under "insert after position q" is a kernel check); (C) per pattern, a kernel-checked fraction-free
  LDL identity for the integer matrix of 2 q_y + mu (sum x)^2 gives positivity.
- The site wants physics/statements/<id>.lean reviewed first, then physics/proofs/<id>.lean (PR title
  "Physics result: monostable-homogeneous-simplex-dimension-nine"; one file per PR; 500 kB limit).

## Rival status (checked 10 Dec 02:35 UTC)

- Validity check only (file compiled with our checkout, content not read): the rival disproof PR #231499 (jsk1004ha)
  compiles without errors in 1419 s and its final theorem depends only on propext, Classical.choice, Quot.sound. It
  is a VALID disproof of the statement of PR #226041 (stability defined by the Gram inequality on auxiliary
  barycentric gradients).
- Four other statement PRs use the geometric definition (#225762 udk13, the earliest, stated as a negation; #227407;
  #235781; #238900). No proof PR targets them. lean/rival/proof-<PR>.lean holds our proof adapted to each of the five
  statements (parts B and C to be pasted in with lean/rival/assemble.py).
- Filing rule agreed with the main session: if #226041 is the statement that merges, do NOT file (a valid rival proof
  exists). If one of the geometric statements merges, file the matching proof-<PR>.lean at once.
