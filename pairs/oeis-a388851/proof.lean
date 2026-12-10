import OMAStatements.S_oeis_a388851
import Mathlib

/-!
Proof idea. Part 1: with `K` the kernel factor, `a! * K = z^2` (the defining set is nonempty,
`m = a!` works), so for `c = K n^2` and `b = c - 1` we get
`a! * b! * c! = (a! * K) * n^2 * (b!)^2 = ((c-1)! * z * n)^2`.
Part 2: with `c = v y^2 + 1 = u x^2` and `b = c - 2`, `c! = c * (c-1) * b!`, so
`a! * b! * c! = (u v) (b!)^2 (v y^2) (u x^2) = (u v b! x y)^2`. The bounds `a < b < c` follow from
`a + 1 < v y^2`.
-/

open OMA.S_oeis_a388851 in
theorem OMA.solution : type_of% @OMA.S_oeis_a388851.main := by
  refine ⟨?_, ?_⟩
  · intro a n ha hlt
    have hmem : kernelFactor a ∈ {m | 0 < m ∧ ∃ z : ℕ, a.factorial * m = z ^ 2} :=
      Nat.sInf_mem ⟨a.factorial, a.factorial_pos, a.factorial, by ring⟩
    obtain ⟨hKpos, z, hz⟩ := hmem
    set K := kernelFactor a with hK
    set c := K * n ^ 2 with hc
    have hc0 : 0 < c := by omega
    refine ⟨a, c - 1, (c - 1).factorial * z * n, ha, by omega, by omega, ?_⟩
    rw [← Nat.mul_factorial_pred hc0.ne']
    have e : a.factorial * (c - 1).factorial * (c * (c - 1).factorial) =
        (a.factorial * K) * n ^ 2 * (c - 1).factorial ^ 2 := by rw [hc]; ring
    rw [e, hz]; ring
  · intro a u v x y ha hfac hux hlt
    set b := v * y ^ 2 - 1 with hb
    have hb1 : b + 1 = v * y ^ 2 := by omega
    have hcb : v * y ^ 2 + 1 = b + 1 + 1 := by omega
    refine ⟨a, b, u * v * b.factorial * x * y, ha, by omega, by omega, ?_⟩
    rw [hcb, Nat.factorial_succ, Nat.factorial_succ, ← hcb, ← hux, hb1, hfac]
    ring
