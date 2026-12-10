# mo-28358 (47 pts, open, solution null)
Formal claim: n even, V : Matrix (Fin n) (Fin n) ℤ with zero diagonal, off-diagonal entries ±1, V j i = -V i j
(skew-symmetry is not even needed) → Odd V.det.  n = 0: det = 1, odd (covered by the general argument).
Proof:
1. Let W := V.map (Int.castRingHom (ZMod 2)). Then W = Matrix.of fun i j => if i = j then 0 else 1
   (entries ±1 cast to 1 since (-1 : ZMod 2) = 1; diagonal 0). ext i j; by_cases i = j.
2. W * W = 1 over ZMod 2 when n even: (W*W) i j = ∑ k, [k≠i][k≠j] = card of univ.filter (k ≠ i ∧ k ≠ j)
   = n-1 if i = j, n-2 otherwise. With n = 2m: n-1 odd → 1, n-2 even → 0 in ZMod 2.
   Lean: Matrix.mul_apply, Finset.sum_boole, Finset.filter_ne' / card_erase, cast to ZMod 2, ZMod.natCast_self /
   (Nat.cast_ofNat), parity via `ZMod.natCast_eq_zero_iff_even`-style lemmas (grep exact names).
3. det W * det W = det (W*W) = det 1 = 1 (Matrix.det_mul, det_one). In ZMod 2, d*d = 1 → d = 1 (fin_cases d / decide).
4. det W = Int.castRingHom _ V.det (RingHom.map_det). So ((V.det : ℤ) : ZMod 2) = 1, hence V.det odd:
   Int.odd_iff_not_even + (ZMod.intCast_zmod_eq_zero_iff_dvd / ZMod.intCast_eq_intCast_iff) — grep names.
Size: ~40-60 lines. Feasibility 9.
