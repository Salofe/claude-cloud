# L39800: Erdos101.erdos_101.R3.H2.R1.H1 (rainbow extraction)

Paper proof. eta = 3 tau / 256, N = 0. Hypothesis NonCollinearFor 5 unused.
1. Lines := biUnion over p in V of chosen A_p. Each L has |V filter L| = 4 (ncard = 4 in linesWithPointsFor).
   Double count incidences: 4|Lines| = sum_p #{L in Lines : p in L} >= sum_p |A_p| >= tau |V|^2.
2. Colourings g : V -> Fin 4 (4^n of them). For fixed L with M = V filter L (card 4), the number of g injective
   on M is 24 * 4^(n-4) (Equiv.piEquivPiSubtypeProd + Fintype.card_embedding_eq). Sum over g of #rainbow lines
   = |Lines| * 24 * 4^(n-4), so some g has 256 * rainbow(g) >= 24 |Lines|, i.e. rainbow >= (3/32)|Lines|
   >= (3 tau/128)|V|^2.  Rainbow (injective on the 4 points) <=> each colour class meets L in exactly one point.
3. Prune: V0' = points of colour 0 with rainbow-degree >= eta|V|; A = rainbow lines whose colour-0 point is in V0'.
   Lines through a point of V0 meet V0 only there, so degrees in V0' are unchanged, and the lost lines number
   < |V| * eta |V|. So |A| >= (3tau/128 - eta)|V|^2 = eta |V|^2.

## Status
ACCEPTED by tools/check.sh (verdict accepted, axioms propext/Classical.choice/Quot.sound, ~25 s compile, ~250 lines).
File: lefttosolve/event142/snipes/Erdos101.erdos_101.R3.H2.R1.H1.lean. Lessons: in the generic counting lemma take
[DecidableEq ι] as an argument, or the Fintype (ι -> Fin 4) instance mismatches the use site and `exact` times out.
