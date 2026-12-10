# Part A (geometry) -- DONE (10 Dec, ~02:00 UTC)

File: lean/PartA.lean. Proves `exists_gradients` with exactly the Interface.lean type; no sorry.
Compile: ~5 s wall (`lake env lean`, pinned Mathlib of /root/oma/.oma/formal-conjectures), no warnings.
Axioms: [propext, Classical.choice, Quot.sound].

Structure:
- `ms9A_dot_comm`, `ms9A_sum_dot` (sum of g = 0 gives sum_l dot (g l) y = 0).
- `ms9A_stable` (purely algebraic): from hsum, hrep (sum_l (g_l . y) v_l = y) and hval
  (g_i . (v_j - v_k) = 0 for j,k != i), if dot(g_i,g_j) < dot(g_i,g_i) for all j != i, then StableFacet v i
  with weights w_l = (1 - dot(g_l,g_i)/D)/10; D > 0 comes from the sum identity.
- `exists_gradients`: affine basis b from hv (affineSpan_eq_top_iff_card_eq_finrank_add_one),
  g i c = linear part of b.coord i applied to the c-th standard vector; facts from AffineBasis.coord_apply,
  sum_coord_apply_eq_one, linear_combination_coord_eq_self, AffineMap.linearMap_vsub.
Pending: nothing.
