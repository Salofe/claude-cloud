# arxiv-2505.22556  PROVE (inversion on R^{p,q}: Lemma 2 and Corollary 1 of the paper)

## Formal claim
p q : Nat, V = (Fin p -> Real) x (Fin q -> Real), form x y = sum_i x.1 i * y.1 i - sum_j x.2 j * y.2 j, Q x = form x x,
O : V ->l[Real] V with Q (O x) = Q x for all x, inversion O x = (Q x)⁻¹ • O x. For x y with Q x != 0, Q y != 0:
 (1) Q (inversion O x) = (Q x)⁻¹
 (2) Q (x - y) = Q x * Q y * Q (inversion O x - inversion O y)
 (3) |Q x| < 1 -> |Q y| < 1 -> Q (x - y) != 0 -> |Q (x - y)| < |Q (inversion O x - inversion O y)|.
True as written (proved results of the paper; p = q = 0 is vacuous because Q = 0 there).

## Proof
Lemmas about `form` (all by unfolding and Finset algebra):
 B1 form x y = form y x                         (simp [form, mul_comm])
 B2 form (c • x) (d • y) = c * d * form x y     (simp [form, Finset.mul_sum, mul_sub]; ring_nf / congr; ring)
 B3 form (x + y) (x + y) = form x x + 2 * form x y + form y y
 B4 form (x - y) (x - y) = form x x - 2 * form x y + form y y
    (simp [form, Finset.sum_add_distrib, Finset.sum_sub_distrib, add_mul, mul_add, sub_mul, mul_sub]; then ring after
     rewriting sum_i y_i x_i = sum_i x_i y_i with Finset.sum_congr / mul_comm)
 B5 (polarization) form (O x) (O y) = form x y: apply the hypothesis to x + y, x, y; O (x+y) = O x + O y (map_add);
    B3 on both sides gives 2 * form (O x) (O y) = 2 * form x y; linarith.
Then with a = Q x != 0, b = Q y != 0, c = form x y:
 (1) Q (a⁻¹ • O x) = a⁻¹ * a⁻¹ * Q (O x) = a⁻¹ * a⁻¹ * a = a⁻¹            (B2, hypothesis, field_simp)
 (2) Q (ix - iy) = Q ix - 2 * form ix iy + Q iy = a⁻¹ - 2 * (a⁻¹ * b⁻¹ * c) + b⁻¹   (B4, (1), B2, B5), and
     Q (x - y) = a - 2 c + b (B4). So a * b * (a⁻¹ - 2 a⁻¹ b⁻¹ c + b⁻¹) = b - 2c + a: field_simp; ring.
 (3) Let w = Q (ix - iy). From (2): |Q (x-y)| = |a| * |b| * |w| (abs_mul). Q (x-y) != 0 gives w != 0, so 0 < |w|.
     |a| * |b| < 1 (mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) ha hb.le, or nlinarith [abs_nonneg a, abs_nonneg b]).
     Hence |a| * |b| * |w| < 1 * |w| by mul_lt_mul_of_pos_right.

## Lean notes
- Work with `Q` unfolded to `form _ _` via `simp only [Q]`/`show`; `inversion` unfolds by `simp only [inversion]`.
- Subtraction of smul terms: B4 is stated for arbitrary vectors, apply it to `a⁻¹ • O x` and `b⁻¹ • O y`.
- Prod/Pi coercions: (x - y).1 i = x.1 i - y.1 i by `Prod.fst_sub, Pi.sub_apply` (simp does it); (c • x).1 i = c * x.1 i by
  `Prod.smul_fst, Pi.smul_apply, smul_eq_mul`.

## Size and risk
50-80 lines, no risk beyond Finset.sum bookkeeping. Two open PRs carry this id: check rivals before building.
