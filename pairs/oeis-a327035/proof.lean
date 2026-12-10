import OMAStatements.S_oeis_a327035

/-!
Proof of the A327035 properties. The recurrence `a(n + 6) = a(n + 3) + a(n)` splits the sequence into
three interleaved Fibonacci sequences: `a(3k) = F(k+1)`, `a(3k+1) = F(k+1)`, `a(3k+2) = F(k)`
(`a_three`). Every term is a Fibonacci number, `F(k+2) > k` gives unboundedness, and four
consecutive terms sort to `F(k), F(k+1), F(k+1), F(k+2)` or `F(k), F(k+1), F(k+2), F(k+2)`
(sorted lists are unique up to permutation), whose maximum is `F(k) + F(k+1)`.
-/

namespace OMA.Helpers.A327035

open OMA.S_oeis_a327035

theorem a_three (k : ℕ) :
    a (3 * k) = Nat.fib (k + 1) ∧ a (3 * k + 1) = Nat.fib (k + 1) ∧ a (3 * k + 2) = Nat.fib k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | _ | k
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨h0, h1, h2⟩ := ih k (by omega)
      obtain ⟨g0, g1, g2⟩ := ih (k + 1) (by omega)
      have f1 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
      have f2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      have arec : ∀ m, a (m + 6) = a (m + 3) + a m := fun m => rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [show 3 * (k + 2) = 3 * k + 6 by ring, arec, show 3 * k + 3 = 3 * (k + 1) by ring, g0,
          h0, show k + 2 + 1 = k + 3 by ring, show k + 1 + 1 = k + 2 by ring]
        omega
      · rw [show 3 * (k + 2) + 1 = (3 * k + 1) + 6 by ring, arec,
          show 3 * k + 1 + 3 = 3 * (k + 1) + 1 by ring, g1, h1, show k + 2 + 1 = k + 3 by ring,
          show k + 1 + 1 = k + 2 by ring]
        omega
      · rw [show 3 * (k + 2) + 2 = (3 * k + 2) + 6 by ring, arec,
          show 3 * k + 2 + 3 = 3 * (k + 1) + 2 by ring, g2, h2, show k + 1 + 1 = k + 2 by ring]
        omega

theorem fib_ge (n : ℕ) : n + 1 ≤ Nat.fib (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + 2 = n + 3 by ring, show n + 3 = (n + 1) + 2 by ring, Nat.fib_add_two]
    have : 1 ≤ Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega)
    rw [show n + 1 + 1 = n + 2 by ring]
    omega

theorem sort_eq (p q : List ℕ) (hp : p.Perm q) (hq : q.Pairwise (· ≤ ·)) :
    p.insertionSort (· ≤ ·) = q :=
  List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ p) hq
    ((List.perm_insertionSort _ p).trans hp)

theorem fib_mono3 (k : ℕ) : Nat.fib k ≤ Nat.fib (k + 1) ∧ Nat.fib (k + 1) ≤ Nat.fib (k + 2) :=
  ⟨Nat.fib_le_fib_succ, Nat.fib_le_fib_succ⟩

theorem four (n : ℕ) : MaxIsSumOfTwoMin (a n) (a (n + 1)) (a (n + 2)) (a (n + 3)) := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 3 ∧ n = 3 * k + r := ⟨n / 3, n % 3, Nat.mod_lt _ (by omega),
    (Nat.div_add_mod n 3).symm⟩
  obtain ⟨h0, h1, h2⟩ := a_three k
  obtain ⟨g0, g1, g2⟩ := a_three (k + 1)
  obtain ⟨m1, m2⟩ := fib_mono3 k
  have e2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  unfold MaxIsSumOfTwoMin
  interval_cases r
  · rw [show 3 * k + 0 = 3 * k by ring, show 3 * k + 1 + 1 = 3 * k + 2 by ring,
      show 3 * k + 1 + 2 = 3 * (k + 1) by ring, h0, h1, h2, g0]
    rw [show k + 1 + 1 = k + 2 by ring]
    rw [sort_eq _ [Nat.fib k, Nat.fib (k + 1), Nat.fib (k + 1), Nat.fib (k + 2)]]
    · simpa using e2
    · exact ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))
    · simp [m1, m2]
      omega
  · rw [show 3 * k + 1 + 1 = 3 * k + 2 by ring, show 3 * k + 1 + 2 = 3 * (k + 1) by ring,
      show 3 * k + 1 + 3 = 3 * (k + 1) + 1 by ring, h1, h2, g0, g1]
    rw [show k + 1 + 1 = k + 2 by ring]
    rw [sort_eq _ [Nat.fib k, Nat.fib (k + 1), Nat.fib (k + 2), Nat.fib (k + 2)]]
    · simpa using e2
    · exact List.Perm.swap _ _ _
    · simp [m1, m2]
      omega
  · rw [show 3 * k + 2 + 1 = 3 * (k + 1) by ring, show 3 * k + 2 + 2 = 3 * (k + 1) + 1 by ring,
      show 3 * k + 2 + 3 = 3 * (k + 1) + 2 by ring, h2, g0, g1, g2]
    rw [show k + 1 + 1 = k + 2 by ring]
    rw [sort_eq _ [Nat.fib k, Nat.fib (k + 1), Nat.fib (k + 2), Nat.fib (k + 2)]]
    · simpa using e2
    · exact List.Perm.cons _ ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans
        (List.Perm.swap _ _ _))
    · simp [m1, m2]
      omega

theorem fib_vals (n : ℕ) : ∃ k, a n = Nat.fib k := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 3 ∧ n = 3 * k + r := ⟨n / 3, n % 3, Nat.mod_lt _ (by omega),
    (Nat.div_add_mod n 3).symm⟩
  obtain ⟨h0, h1, h2⟩ := a_three k
  interval_cases r
  · exact ⟨k + 1, by simpa using h0⟩
  · exact ⟨k + 1, h1⟩
  · exact ⟨k, h2⟩

theorem unbounded (B : ℕ) : ∃ n, B < a n :=
  ⟨3 * (B + 1), by rw [(a_three (B + 1)).1, show B + 1 + 1 = B + 2 by ring]; have := fib_ge B; omega⟩

end OMA.Helpers.A327035

theorem OMA.solution : type_of% @OMA.S_oeis_a327035.main :=
  ⟨OMA.Helpers.A327035.fib_vals, OMA.Helpers.A327035.unbounded, OMA.Helpers.A327035.four⟩
