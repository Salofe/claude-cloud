import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R3.H2.R3 of Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R3.H2
-- Credit: @Salofe

/-!
# Erdős 142, quasipolynomial van der Waerden for five or more terms: from the interval to `ℤ/pℤ`

The step asks, for every `k ≥ 5`, for constants `C, A > 0` such that, for all large `q`, every `q`-colouring of
`[1, N]`, `N = ⌈exp (C (log q)^A)⌉`, has a monochromatic `k`-term progression with positive step.

Quantitative van der Waerden arguments (density increments with higher-order Fourier analysis) live
naturally in a cyclic group `ℤ/pℤ`. This reduction separates the classical transfer from the open
colouring bound.

* `H1` (known, proved separately): colour a residue `x` of `ℤ/pℤ`, `2N < p ≤ 4N`, by its block
  `v / N ∈ {0, 1, 2, 3}` and the colour of `v % N + 1 ∈ [1, N]`, where `v` is the least
  nonnegative representative (encoded as `4 · f (v % N + 1) + v / N`). A monochromatic progression
  with nonzero step in `ℤ/pℤ` stays in one block; shifted back to `[0, N)`, consecutive
  differences lie in `[-N, N]` and agree modulo `p > 2N`, so the terms form a genuine
  progression, read backwards if its difference is negative. This gives a monochromatic
  progression of `f` in `[1, N]` with positive step.
* `H2` (open): with the same kind of constants, every colouring of `ℤ/pℤ` with `4q` colours, for
  every prime `p` in `(2N, 4N]` (one exists by Bertrand's postulate), has a monochromatic
  `k`-term progression with nonzero step.

What is known and what is open: the cyclic and the interval statements imply each other up to a
factor `4` in the number of colours and in `N`, which a quasipolynomial bound absorbs. The best
known bounds for `k ≥ 5` come from the density bounds of Leng, Sah and Sawhney,
`N exp (-(log log N)^c)`, which give only `N ≤ exp (exp (q^C))`; the quasipolynomial bound is
open, so `H2` is open exactly as the step is.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3

open Filter

/-- Transfer: a monochromatic nonzero-step progression of the block colouring of `ℤ/pℤ`,
`2N < p ≤ 4N`, gives a monochromatic positive-step progression of `f` in `[1, N]`. -/
def H1 : Prop :=
  ∀ (k N p : ℕ) (f : ℕ → ℕ), 2 ≤ k → 0 < N → 2 * N < p → p ≤ 4 * N →
    (∃ a d : ZMod p, d ≠ 0 ∧ ∀ i < k,
      4 * f ((a + (i : ZMod p) * d).val % N + 1) + (a + (i : ZMod p) * d).val / N =
        4 * f (a.val % N + 1) + a.val / N) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ Finset.Icc 1 N ∧ f (a + i * d) = f a

/-- Quasipolynomial van der Waerden bound for `k ≥ 5` terms in `ℤ/pℤ` with `4q` colours, for primes
`p` between `2N` and `4N`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ᶠ q : ℕ in atTop, ∀ p : ℕ, p.Prime →
    2 * ⌈Real.exp (C * Real.log (q : ℝ) ^ A)⌉₊ < p →
    p ≤ 4 * ⌈Real.exp (C * Real.log (q : ℝ) ^ A)⌉₊ →
    ∀ g : ZMod p → ℕ, (∀ x, g x < 4 * q) →
    ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i < k, g (a + (i : ZMod p) * d) = g a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3.H2 := by
  intro h1 h2 k hk
  obtain ⟨C, A, hC, hA, hev⟩ := h2 k hk
  refine ⟨C, A, hC, hA, ?_⟩
  filter_upwards [hev] with q hq
  intro c
  have hN : 0 < ⌈Real.exp (C * Real.log (q : ℝ) ^ A)⌉₊ := Nat.ceil_pos.mpr (Real.exp_pos _)
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul
    (2 * ⌈Real.exp (C * Real.log (q : ℝ) ^ A)⌉₊) (by omega)
  haveI : NeZero p := ⟨by omega⟩
  have hg : ∀ x : ZMod p,
      4 * (c (x.val % ⌈Real.exp (C * Real.log (q : ℝ) ^ A)⌉₊ + 1) : ℕ) +
        x.val / ⌈Real.exp (C * Real.log (q : ℝ) ^ A)⌉₊ < 4 * q := by
    intro x
    have hx : x.val < p := ZMod.val_lt x
    have hb : x.val / ⌈Real.exp (C * Real.log (q : ℝ) ^ A)⌉₊ < 4 :=
      Nat.div_lt_of_lt_mul (by omega)
    have hc := (c (x.val % ⌈Real.exp (C * Real.log (q : ℝ) ^ A)⌉₊ + 1)).isLt
    omega
  obtain ⟨a, d, hd, hmono⟩ := hq p hp hlt (by omega)
    (fun x ↦ 4 * (c (x.val % ⌈Real.exp (C * Real.log (q : ℝ) ^ A)⌉₊ + 1) : ℕ) +
      x.val / ⌈Real.exp (C * Real.log (q : ℝ) ^ A)⌉₊) hg
  obtain ⟨a', d', hd', hap⟩ := h1 k ⌈Real.exp (C * Real.log (q : ℝ) ^ A)⌉₊ p
    (fun x ↦ (c x : ℕ)) (by omega) hN hlt (by omega) ⟨a, d, hd, hmono⟩
  exact ⟨a', d', hd', fun i hi ↦ ⟨(hap i hi).1, Fin.ext (hap i hi).2⟩⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3
