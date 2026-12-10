import OMAStatements.S_mo_250617
import Mathlib

/-! For each `k ≤ 5` the kernel computes the multiset of cycle counts of the permutations of `Fin k` (the unsigned
Stirling numbers of the first kind). The sum is then an explicit polynomial in `n`, equal to the falling factorial
`(n + k - 1)(n + k - 2)...n = k! * C(n + k - 1, k)`. -/

namespace OMA.Helpers

open OMA.S_mo_250617

theorem sumcyc250617 (k n : ℕ) : ∑ π : Equiv.Perm (Fin k), n ^ cyc π =
    ((Finset.univ.val.map (@cyc k)).map (fun c => n ^ c)).sum := by
  rw [Multiset.map_map]
  rfl

theorem rhs250617 (k n : ℕ) : k.factorial * Nat.choose (n + k - 1) k = (n + k - 1).descFactorial k := by
  rw [Nat.descFactorial_eq_factorial_mul_choose]

theorem m1 : Finset.univ.val.map (@cyc 1) = {1} := by decide +kernel
theorem m2 : Finset.univ.val.map (@cyc 2) = {1, 2} := by decide +kernel
theorem m3 : Finset.univ.val.map (@cyc 3) = Multiset.replicate 2 1 + Multiset.replicate 3 2 + {3} := by
  decide +kernel
theorem m4 : Finset.univ.val.map (@cyc 4) =
    Multiset.replicate 6 1 + Multiset.replicate 11 2 + Multiset.replicate 6 3 + {4} := by
  decide +kernel
theorem m5 : Finset.univ.val.map (@cyc 5) =
    Multiset.replicate 24 1 + Multiset.replicate 50 2 + Multiset.replicate 35 3 +
      Multiset.replicate 10 4 + {5} := by
  decide +kernel

end OMA.Helpers

theorem OMA.Helpers.desc250617 (m : ℕ) :
    (m + 4).descFactorial 5 = (m + 4) * ((m + 3) * ((m + 2) * ((m + 1) * m))) ∧
    (m + 3).descFactorial 4 = (m + 3) * ((m + 2) * ((m + 1) * m)) ∧
    (m + 2).descFactorial 3 = (m + 2) * ((m + 1) * m) ∧
    (m + 1).descFactorial 2 = (m + 1) * m ∧ m.descFactorial 1 = m := by
  have h1 : m.descFactorial 1 = m := Nat.descFactorial_one m
  have h2 : (m + 1).descFactorial 2 = (m + 1) * m := by
    rw [Nat.succ_descFactorial_succ, h1]
  have h3 : (m + 2).descFactorial 3 = (m + 2) * ((m + 1) * m) := by
    rw [show m + 2 = (m + 1) + 1 from rfl, Nat.succ_descFactorial_succ, h2]
  have h4 : (m + 3).descFactorial 4 = (m + 3) * ((m + 2) * ((m + 1) * m)) := by
    rw [show m + 3 = (m + 2) + 1 from rfl, Nat.succ_descFactorial_succ, h3]
  have h5 : (m + 4).descFactorial 5 = (m + 4) * ((m + 3) * ((m + 2) * ((m + 1) * m))) := by
    rw [show m + 4 = (m + 3) + 1 from rfl, Nat.succ_descFactorial_succ, h4]
  exact ⟨h5, h4, h3, h2, h1⟩

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_250617.main := by
  intro k h1 h5 n
  rw [sumcyc250617, rhs250617]
  obtain ⟨d5, d4, d3, d2, d1⟩ := desc250617 n
  interval_cases k
  · rw [m1, show n + 1 - 1 = n by omega, d1]
    simp
  · rw [m2, show n + 2 - 1 = n + 1 by omega, d2]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton]
    ring
  · rw [m3, show n + 3 - 1 = n + 2 by omega, d3]
    simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate,
      Multiset.map_singleton, Multiset.sum_singleton, smul_eq_mul]
    ring
  · rw [m4, show n + 4 - 1 = n + 3 by omega, d4]
    simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate,
      Multiset.map_singleton, Multiset.sum_singleton, smul_eq_mul]
    ring
  · rw [m5, show n + 5 - 1 = n + 4 by omega, d5]
    simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate,
      Multiset.map_singleton, Multiset.sum_singleton, smul_eq_mul]
    ring
