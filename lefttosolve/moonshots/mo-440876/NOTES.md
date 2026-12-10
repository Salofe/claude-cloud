# mo-440876: elements of C2 * ... * C2 as products of involutions pairwise non-conjugate in the subgroup they generate

Target on main since 10 Dec 03:42 UTC (statement PR #114928), 48 points, desk lease
50315026-08ff-40e6-b7a4-e51e11a44df2 (Salofe). Claim check 04:12 UTC: no proof PR after the merge; an older rival batch
(#195204, 5 Dec) mentions the id with its own statement version. Statement: statement.lean in this folder.

RESULT (10 Dec 05:11 UTC): the statement is FALSE (n = 4, w = a b a b c d b a d c d c). Proof: plan.md. Lean disproof:
Disproof.lean, accepted by the official checker; two reviews confirmed (review-math.md, review-lean.md). The
"conjecture" in point 3 below (minimal deletion sets are valid) is also false. Open: is the statement true for n = 3?
(every word up to length 17 has a valid list.)

## Analysis so far (prize session, 04:15-04:35 UTC)

G = W_n = free product of n copies of C2 with generators a_1..a_n = universal Coxeter group; it acts on its Cayley
tree (vertices = G, edge {p, p a_i} with label a_i). Involutions = reflections = conjugates p a_i p^-1 = "walls" (edges).

1. The property is invariant under conjugation of g (conjugate the whole list).
2. Necessary: a list l works iff its elements are a free-product basis of H = <l> (H is a free product of C2's by
   Kurosh; distinct basis elements are separated by H^ab). So g must be the product, each once, of a basis of a
   reflection subgroup. Reflection length is unbounded, so long lists are needed (e.g. (abc)^3 needs 5).
3. SUFFICIENT geometric form (billiard): let R be a finite subtree containing vertex 1. Let G act on R on the right
   by: p.x = px if the edge is inside R, p.x = p if the edge leaves R (a mirror). If the trajectory of the reduced
   word g from vertex 1 returns to 1 and bounces off every mirror at most once, then g is the product, in order, of
   the reflections in the mirrors it bounced off, these are canonical generators of the reflection group of R, hence
   pairwise non-conjugate in the group they generate. Equivalent: delete letters from the word (the bounces) so that
   the kept letters form a closed walk in the tree (Dyer's deletion description of reflection length) with all
   deleted walls distinct and never traversed.
   Examples: (ab)^k = a . (a(ab)^k): R = path of length about k/2. (abc)^2 = a . b . cac . cbc: R = {1, c}.
   (abc)^3 ~ bcabcabca: R = path u -a- v -c- w, mirrors (u,b),(u,c),(v,b),(w,a),(w,b): 5 reflections.
   Letter-by-letter induction works in two cases (new letter hits an unused mirror: add it; hits a used mirror r_j:
   replace r_i by r_j r_i r_j for the later i and glue the mirror image of R across it) and FAILS when the new edge is
   inside R (happens for (abc)^3 at the 7th letter): a global rearrangement (Hurwitz moves / a minimal deletion set)
   is needed. Conjecture: a deletion set of minimal size always gives a valid configuration.
4. LEAN-FRIENDLY CERTIFICATE (no tree theory, no Kurosh): let theta : G -> Perm(X x A) be a homomorphism commuting
   with the translations (x, v) -> (x, v + w) (A an abelian group; on generators: a_i acts by an involution pi_i of X
   and adds c_i(x) with c_i(pi_i x) = -c_i(x)). If every element s of a set S satisfies theta(s)(x0, 0) = (x0, c_s),
   then h -> second coordinate of theta(h)(x0, 0) is a homomorphism chi on closure S, so chi is constant on conjugacy
   classes under closure S: s, s' in S with c_s != c_s' are not conjugate by any h in closure S. For a billiard
   configuration take X = R, A = (Z/2)^(mirrors), c = indicator of the mirror: chi(reflection in mirror w) = e_w.
   homomorphisms out of FreeC2 n are Monoid.CoprodI.lift of one involution per generator.

## Open points

- A proof that every reduced word admits a valid billiard configuration (or another basis factorization), in a form
  that can be done by recursion on words in Lean; or a counterexample (then the statement is false and a disproof
  needs: no basis factorization exists).
- Lean: elements of Monoid.CoprodI as words (Monoid.CoprodI.Word), recursion, construction of X and theta.

## Update 10 Dec 04:58 UTC (mathematics task): the statement is FALSE - see plan.md

- Counterexample n = 4, g = ababcdbadcdc = u^2 v^-1 u^-1 v^2 (u = ab, v = dc): no valid list exists. Complete
  elementary proof and Lean design in plan.md (fold action along the walls of H; finite check that the folded path of
  g closes only when H = G; S_4 quotient with rho(g) = 1 in which <= 4 transpositions with product 1 are never
  transitive). Search program search.py, log search-log.txt. File a DISPROOF (after two skeptical reviews).
- The conjecture above (minimal deletion sets are valid billiards) is false; billiards are not even sufficient from
  n = 4 on (abacad = a * b * aca * d needs a non-canonical basis). For n = 3 every word up to length 17 has a billiard.
