# arxiv-2303.05723  PROVE (connected split graphs are 3-admissible)

## Formal claim
For every V : Type with Fintype V and G : SimpleGraph V: G.Connected and IsSplit G (exists K : Set V, G.IsClique K and
no two vertices of the complement of K are adjacent) imply: exists T <= G with T.IsTree and
for all x y, G.Adj x y -> T.dist x y <= 3.     (Known fact, stated in the abstract; no gap in the statement.)

## Argument
Use classical. Let hK : G.IsClique K, hI : independent complement.
Case A: K is empty. Then no two vertices are adjacent (both lie in the complement), so G = bot. G connected gives
  Nonempty V and, for u != v, a walk u..v which is not nil (Walk.exists_eq_cons_of_ne) hence an adjacency: contradiction.
  So V is a subsingleton. Take T = G: T <= G, connected, acyclic (G = bot, isAcyclic_bot), distance claim vacuous.
Case B: pick c in K.
1. Every v not in K has a G-neighbour, and it lies in K: v != c, take a walk v..c from connectivity,
   Walk.exists_eq_cons_of_ne gives G.Adj v w; w in K because the complement is independent. Choose nb v (Classical.choose).
2. Parent map par : V -> V, par v = if v in K then c else nb v. Facts:
   (P1) par c = c; (P2) v in K -> par v = c; (P3) v not in K -> par v in K and G.Adj v (par v);
   (P4) v != c -> par v != v  (v in K: par v = c != v; v not in K: par v in K).
3. T := SimpleGraph.fromRel (fun a b => par a = b).  SimpleGraph.fromRel_adj: T.Adj a b iff a != b and (par a = b or par b = a).
4. T <= G: if a != b and par a = b: a in K gives b = c in K, a != c, so hK gives G.Adj a c; a not in K: (P3). Symmetric case same.
5. Reachability to c: v in K: v = c or T.Adj v c. v not in K: T.Adj v (par v) and par v in K. Hence T.Connected
   (Nonempty from c; Preconnected by Reachable.trans through c).
6. Acyclic by edge count: Mathlib `SimpleGraph.isTree_iff_connected_and_card` (Combinatorics/SimpleGraph/Acyclic.lean):
   T.IsTree iff T.Connected and Nat.card T.edgeSet + 1 = Nat.card V.
   - `Connected.card_vert_le_card_edgeSet_add_one` gives Nat.card V <= Nat.card T.edgeSet + 1.
   - Reverse: the map phi : {v // v != c} -> T.edgeSet, v |-> s(v, par v) (an edge by P4 and fromRel_adj) is surjective:
     an edge s(a,b) with a != b, par a = b is phi a (a != c because par c = c would give a = b); with par b = a it is phi b
     (Sym2.eq_swap). So Nat.card T.edgeSet <= Nat.card {v // v != c} (Nat.card_le_card_of_surjective) and
     Nat.card {v // v != c} + 1 = Nat.card V (Fintype.card_subtype_compl / Finset.card_erase_of_mem, Nat.card_eq_fintype_card).
   Only the surjection is needed, no injectivity.
7. Distances (T connected, so SimpleGraph.Connected.dist_triangle applies):
   (D1) v in K -> T.dist v c <= 1: v = c gives dist_self = 0; otherwise T.Adj v c and dist_eq_one_iff_adj.
   (D2) any v -> T.dist v c <= 2: v in K by D1; else dist v (par v) = 1 (adjacent) and D1 for par v, triangle.
   For G.Adj x y: not both outside K, so one of x, y is in K. T.dist x y <= T.dist x c + T.dist c y (dist_comm for the
   second) <= 1 + 2 or 2 + 1 = 3.

## Mathlib names confirmed by grep
SimpleGraph.fromRel_adj (Basic.lean:140), isTree_iff_connected_and_card (Acyclic.lean:483),
Connected.card_vert_le_card_edgeSet_add_one (Acyclic.lean:472), SimpleGraph.dist_eq_one_iff_adj, dist_comm, dist_self,
Connected.dist_triangle (Metric.lean), Walk.exists_eq_cons_of_ne (Walk/Basic.lean:81), Nat.card_le_card_of_surjective
(SetTheory/Cardinal/Finite.lean:98), isAcyclic_bot.

## Size and risk
120-180 lines. Risk: edgeSet subtype plumbing in step 6 (Sym2 membership: mem_edgeSet, Sym2.eq_iff) and the case A
subsingleton argument. No mathematical difficulty. Six open PRs carry this id: check rivals before building.
