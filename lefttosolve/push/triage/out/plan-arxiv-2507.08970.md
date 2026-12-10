# Plan: arxiv-2507.08970 (Hermite normal form of a 2x2 integer matrix, positive determinant)

Verdict: prove. Nature: known theorem (the formal statement is Yang's Lemma 4.2(a) in genus one,
far weaker than the paper's modularity conjecture). Mathematics certain; Lean about 30 lines.

RACE WARNING: meta.json lists two open PRs titled exactly with this id, both filed 2026-12-09
(#239703 bigdegenenergy, #239768 Interne52105110). They are very probably proofs waiting for a
verdict. Run the competitor check before building; if either is a valid proof PR, do not file.

## Exact formal claim

Module `OMAStatements.S_arxiv_2507_08970`, namespace `OMA.S_arxiv_2507_08970`:

    theorem main : ∀ (l : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ),
        0 < l → M.det = l →
        ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U.det = 1 ∧
          ∃ a b d : ℤ, 0 < a ∧ a * d = l ∧ U * M = !![a, b; 0, d]

No junk values, no natural subtraction: everything is in ℤ. Both hypotheses are used
(`0 < l` only to exclude the zero first column; `l ≠ 0` would suffice). No condition on `b`
(no reduction `0 ≤ b < d` is asked), no sign condition on `d` (it follows: d = l / a > 0).

## Mathematical argument

Write p = M 0 0, q = M 0 1, r = M 1 0, s = M 1 1.

1. `Matrix.det_fin_two M : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0`, so hdet : p*s - q*r = l.
2. Let g := (Int.gcd p r : ℤ). Facts:
   - hb : g = p * x + r * y with x := Int.gcdA p r, y := Int.gcdB p r
     (`Int.gcd_eq_gcd_ab p r`, Mathlib/Data/Int/GCD.lean line 172).
   - `Int.gcd_dvd_left p r : (Int.gcd p r : ℤ) ∣ p`, `Int.gcd_dvd_right p r : ... ∣ r`
     (Lean core, Init/Data/Int/Gcd.lean lines 50 and 53; explicit arguments in v4.33.1, use `_ _`
     or `..` if the binder style differs). Obtain p' r' with hp : p = g * p', hr : r = g * r'.
3. g ≠ 0: if g = 0 then hp, hr give p = 0 and r = 0, so hdet gives l = 0, contradicting 0 < l
   (after `rw [hg0] at hp hr; simp at hp hr; subst/rw; simp at hdet; omega`). Alternative:
   `Int.gcd_pos_iff : 0 < Int.gcd a b ↔ a ≠ 0 ∨ b ≠ 0` (core, Gcd.lean line 334).
   Also 0 ≤ g (`Int.natCast_nonneg _` / `Int.ofNat_nonneg`), hence 0 < g.
4. Bezout normalised: substituting hp, hr into hb gives g * (p' * x + r' * y) = g * 1, and
   `mul_left_cancel₀ hg0` gives hu : p' * x + r' * y = 1.
   (Lean: `have : g * (p' * x + r' * y) = g * 1 := by linear_combination x * hp + y * hr - hb`
   up to sign; let `linear_combination` find it, the identity is
   g*(p'x + r'y) - g = -(g - (p x + r y)) - x (p - g p') - y (r - g r').)
5. Witnesses:
   - U := !![x, y; -r', p'];  det U = x * p' - y * (-r') = 1 by `Matrix.det_fin_two_of` and hu
     (`rw [Matrix.det_fin_two_of]; linear_combination hu`).
   - a := g, b := x * q + y * s, d := p' * s - r' * q.
   - 0 < a: step 3.
   - a * d = l: `linear_combination hdet - s * hp + q * hr`
     (identity: g p' s - g r' q - l = (p s - q r - l) - s (p - g p') + q (r - g r')).
   - U * M = !![a, b; 0, d]: prove entrywise:
     `ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]`
     leaves four integer goals (in terms of `M 0 0` etc.; so do NOT introduce p q r s by `set`
     unless simp sees through them: simplest is to state hp, hr, hb, hdet directly about
     `M 0 0`, `M 1 0`, `M 0 1`, `M 1 1`):
       (0,0)  x * M 0 0 + y * M 1 0 = g            : `linear_combination -hb` (sign as needed)
       (0,1)  x * M 0 1 + y * M 1 1 = b            : `ring` / rfl
       (1,0)  -r' * M 0 0 + p' * M 1 0 = 0         : `linear_combination (-r') * hp + p' * hr`
       (1,1)  -r' * M 0 1 + p' * M 1 1 = d         : `ring`
     Alternative route: `rw [Matrix.eta_fin_two M, Matrix.mul_fin_two]` then `congr` and close
     the entries (Mathlib/LinearAlgebra/Matrix/Notation.lean lines 468 and 479).

## Where the difficulty is

None mathematically. Lean friction only: (i) coercion `(Int.gcd p r : ℤ)` versus ℕ in the
positivity step; (ii) shape of the goals after `fin_cases` + `simp` (matrix literal entries
show as `Matrix.of ![![..]] i j`; `simp [Matrix.mul_apply, Fin.sum_univ_two]` or
`Matrix.cons_val_zero`, `Matrix.cons_val_one`, `Matrix.head_cons` normalise them). If `simp`
closes or rearranges a goal, finish each with `linear_combination`/`ring`/`nlinarith`-free steps
as above. All tactics needed (`linear_combination`, `fin_cases`) are already imported by the
statement module; the proof file may `import Mathlib` anyway.

## Numeric evidence

Python check of exactly this construction (extended Euclid, U = [[x, y], [-r/g, p/g]]) on
99,430 random matrices with entries in [-30, 30] and positive determinant: det U = 1,
U*M = [[g, x q + y s], [0, (p s - r q)/g]], g > 0, g * d = l in every case
(script: scratchpad arx/arx8_08/hnf.py).

## Lean size estimate

25 to 40 lines, one theorem, no helpers needed. Compile time a few seconds beyond the import.
