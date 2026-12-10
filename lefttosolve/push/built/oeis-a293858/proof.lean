import OMAStatements.S_oeis_a293858
import Mathlib

namespace OMA.Helpers

open OMA.S_oeis_a293858

theorem a293858_mem_good {n q : ℕ} :
    q ∈ goodPrimes n ↔ q ≤ n / 2 ∧ q.Prime ∧ (n - q).Prime := by
  unfold goodPrimes
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

theorem a293858_mem_failed {n q : ℕ} :
    q ∈ failedPrimes n ↔ q.Prime ∧ nearest n < q ∧ q ≤ n / 2 := by
  unfold failedPrimes
  rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  tauto

theorem a293858_le_nearest {n q : ℕ} (h : q ∈ goodPrimes n) : q ≤ nearest n := by
  unfold nearest
  exact Finset.le_sup (f := id) h

theorem a293858_part1 : ∀ n : ℕ, Even n →
      (∃ q : ℕ, q ≤ n / 2 ∧ q.Prime ∧ (n - q).Prime) →
      ∃ (p : ℕ) (P : List ℕ),
        p = nearest n ∧ p ≤ n / 2 ∧ p.Prime ∧ (n - p).Prime ∧
        P.SortedGT ∧
        (∀ q : ℕ, q ∈ P ↔ q.Prime ∧ p < q ∧ q ≤ n / 2) ∧
        (∀ q ∈ P, ¬ (n - q).Prime) ∧
        (∀ q : ℕ, q ≤ n / 2 → q.Prime → (n - q).Prime →
          n - 2 * p ≤ n - 2 * q) ∧
        P.length = failureCount n ∧ (Nat.Prime (n / 2) → P = []) := by
  intro n hn hq
  obtain ⟨q0, hq0⟩ := hq
  have hne : (goodPrimes n).Nonempty := ⟨q0, a293858_mem_good.mpr hq0⟩
  obtain ⟨p0, hp0, hp0e⟩ := Finset.exists_mem_eq_sup (goodPrimes n) hne id
  have hpe : nearest n = p0 := hp0e
  have hpmem : nearest n ∈ goodPrimes n := by rw [hpe]; exact hp0
  obtain ⟨hple, hpp, hpc⟩ := a293858_mem_good.mp hpmem
  refine ⟨nearest n, (failedPrimes n).sort (· ≥ ·), rfl, hple, hpp, hpc,
    Finset.sortedGT_sort _, ?_, ?_, ?_, ?_, ?_⟩
  · intro q
    rw [Finset.mem_sort, a293858_mem_failed]
  · intro q hq hc
    rw [Finset.mem_sort, a293858_mem_failed] at hq
    have := a293858_le_nearest (a293858_mem_good.mpr ⟨hq.2.2, hq.1, hc⟩)
    omega
  · intro q h1 h2 h3
    have := a293858_le_nearest (a293858_mem_good.mpr ⟨h1, h2, h3⟩)
    omega
  · rw [Finset.length_sort]
    rfl
  · intro hpr
    obtain ⟨k, rfl⟩ := hn
    have hk : (k + k) / 2 = k := by omega
    have hk2 : k + k - k = k := by omega
    have hmem : (k + k) / 2 ∈ goodPrimes (k + k) := by
      rw [a293858_mem_good]
      refine ⟨le_refl _, hpr, ?_⟩
      rw [hk, hk2]
      rw [hk] at hpr
      exact hpr
    have hle := a293858_le_nearest hmem
    rw [List.eq_nil_iff_forall_not_mem]
    intro q hq
    rw [Finset.mem_sort, a293858_mem_failed] at hq
    omega

theorem a293858_rec : recordPrefix 148 = [16, 44, 92, 148] := by decide +kernel

theorem a293858_f16 : failureCount 16 = 1 := by decide +kernel

theorem a293858_f44 : failureCount 44 = 2 := by decide +kernel

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a293858.main :=
  ⟨OMA.Helpers.a293858_part1, OMA.Helpers.a293858_rec, OMA.Helpers.a293858_f16,
    OMA.Helpers.a293858_f44⟩
