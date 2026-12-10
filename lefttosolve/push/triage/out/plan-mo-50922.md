# mo-50922 (prove; feasibility 8; pure field algebra over ℚ)
Formal claim `classification` = conjunction of four parts (all over ℚ), with
onSurface b x y : x^2*y^2+1 = (x^2+y^2)*b^2;  onConic b C D : D^2 - b^4*C^2 = 1 - b^4;
projection b x y = ((2b²-x²-y²)/(2b²), (x²-y²)/2);
roots v = if (Rat.sqrt v)^2 = v then {Rat.sqrt v, -Rat.sqrt v} else ∅;
lifts b C D = (roots (b²+D-b²C)).product (roots (b²-D-b²C));
lineParam b t = (((1-b⁴)/t - t)/(2b²), (t + (1-b⁴)/t)/2).
 (1) ∀ x y, ¬ onSurface 0 x y
 (2) ∀ b x y, b^2 = 1 → (onSurface b x y ↔ x^2 = 1 ∨ y^2 = 1)
 (3) ∀ b C D, b ≠ 0 → onConic b C D → ∀ x y, (x,y) ∈ lifts b C D ↔ onSurface b x y ∧ projection b x y = (C,D)
 (4) ∀ b x y, b ≠ 0 → b^4 ≠ 1 → (onSurface b x y ↔ ∃ t, t ≠ 0 ∧ (x,y) ∈ lifts b (lineParam b t).1 (lineParam b t).2)
All four are true (sympy-checked identities below). No junk: division only by b, t (both ≠ 0 where used).

## Key lemma R (the only non-algebra step)
`mem_roots (v x : ℚ) : x ∈ roots v ↔ x^2 = v`.
- Mathlib: `Rat.exists_mul_self (x : ℚ) : (∃ q, q * q = x) ↔ Rat.sqrt x * Rat.sqrt x = x` (Mathlib/Data/Rat/Sqrt.lean).
- unfold roots; split_ifs with h.
  - h : (Rat.sqrt v)^2 = v. simp [Finset.mem_insert, Finset.mem_singleton]; goal x = s ∨ x = -s ↔ x^2 = v with s := Rat.sqrt v.
    (→) rintro (rfl|rfl); exact h / by rw [neg_sq]; exact h. (←) x^2 = v = s^2 → `sq_eq_sq_iff_eq_or_eq_neg` (or `sq_eq_sq'`,
    or: (x-s)*(x+s)=0 by nlinarith/ring_nf, then mul_eq_zero, linarith).
  - h : ¬ (Rat.sqrt v)^2 = v. Goal x ∈ ∅ ↔ x^2 = v: simp; intro hx; apply h; rw [sq]; exact (Rat.exists_mul_self v).mp ⟨x, by rw [← sq]; exact hx⟩.
Lemma L: `mem_lifts : (x,y) ∈ lifts b C D ↔ x^2 = b^2 + D - b^2*C ∧ y^2 = b^2 - D - b^2*C` := by
  unfold lifts; rw [Finset.product_eq_sprod, Finset.mem_product] (or `Finset.mem_product` directly), mem_roots, mem_roots.

## Proofs
(1) intro x y h; unfold onSurface at h; nlinarith [sq_nonneg (x*y)]   (h: x²y²+1 = 0 after `simp at h`/ring_nf).
(2) intro b x y hb; unfold onSurface; rw [hb, mul_one]; constructor
   - intro h; have : (x^2-1)*(y^2-1) = 0 := by linear_combination h; rcases mul_eq_zero.mp this with h|h; left/right; linarith.
   - rintro (h|h) <;> rw [h] <;> ring.
(3) intro b C D hb hc x y; rw [mem_lifts]; unfold onSurface projection; rw [Prod.mk.injEq]; unfold onConic at hc.
   have hb2 : (2*b^2) ≠ 0 := by positivity.  Then
   - (→) ⟨hx, hy⟩: surface: x²y²+1 = (b²-b²C)² - D² + 1 and (x²+y²)b² = 2b⁴(1-C); difference = b⁴C² - D² + 1 - b⁴ = -(conic).
     `rw [hx, hy]`-free way: `linear_combination (y^2)*hx + (b^2+D-b^2*C)*hy - b^2*hx - b^2*hy - hc` (adjust coefficients with
     `linear_combination (exp := 1) ...`; safest: substitute X := x^2, Y := y^2 via `set`, then `subst`/nlinarith-free ring identity:
     (b²+D-b²C)(b²-D-b²C)+1-(2b²-2b²C)b² = -(D²-b⁴C²-(1-b⁴)).)
     projection: `rw [div_eq_iff hb2]`, linarith [hx, hy]; second: `(x^2-y^2)/2 = D` by rw [hx,hy]; ring.
   - (←) ⟨hs, hC, hD⟩: from hC: `rw [div_eq_iff hb2] at hC` gives 2b²-x²-y² = C*(2b²); from hD: x²-y² = 2D (field_simp/linarith).
     Then x² = b²+D-b²C and y² = b²-D-b²C by linarith. (hs unused.)
(4) intro b x y hb hb4; constructor
   - (→) intro hs. Take t := x^2 - b^2.
     Identity (from hs): (x²-b²)*(b²-y²) = 1 - b⁴  [linear_combination hs up to sign: (x²-b²)(b²-y²) - (1-b⁴) = -(x²y²+1-(x²+y²)b²)].
     Hence t ≠ 0 (else 1-b⁴ = 0, contradicting hb4: `intro h0; apply hb4; rw [h0, zero_mul] at this; linarith`).
     Also (1-b⁴)/t = b² - y² (eq_div_iff ht).
     refine ⟨t, ht, ?_⟩; rw [mem_lifts]; simp only [lineParam]; constructor
       x² = b² + (t+(1-b⁴)/t)/2 - b²*(((1-b⁴)/t - t)/(2b²)): rewrite (1-b⁴)/t = b²-y², field_simp, ring  (value: b² + t = x²).
       y² = b² - (t+(1-b⁴)/t)/2 - b²*(((1-b⁴)/t - t)/(2b²)) = b² - (1-b⁴)/t = y². Same.
     Tip: first prove `hDm : D' - b^2*C' = t` and `hDp : D' + b^2*C' = (1-b^4)/t` for C' D' the lineParam components
     (field_simp; ring), then both goals are linarith.
   - (←) rintro ⟨t, ht, hm⟩; rw [mem_lifts] at hm; simp only [lineParam] at hm; obtain ⟨hx, hy⟩ := hm.
     With hDm, hDp as above: x² = b² + t, y² = b² - (1-b⁴)/t. Then unfold onSurface; rw [hx', hy']; field_simp; ring.
     (Check: (b²+t)(b²-(1-b⁴)/t)+1 = 2b⁴ + b²(t-(1-b⁴)/t) = (2b²+t-(1-b⁴)/t)b².)
   Alternative for (←): apply part (3) with onConic b C' D' (true for all t ≠ 0: D'²-b⁴C'² = (D'-b²C')(D'+b²C') = 1-b⁴).

## Numeric / symbolic evidence
sympy: with X=b²+D-b²C, Y=b²-D-b²C: X*Y+1-(X+Y)b² = -(D²-b⁴C²-(1-b⁴)); lineParam satisfies the conic identically and
D'-b²C' = t; projection gives D-b²C = x²-b², D+b²C = b²-y². All verified.

## Difficulty / size
Only friction: Finset.product membership form, the `if` in roots (DecidableEq ℚ), and field_simp with b, t. ~80-120 lines.
Flag risk: medium-high (statement is a worked algebraic reparametrisation, not the MO question about rational points).
