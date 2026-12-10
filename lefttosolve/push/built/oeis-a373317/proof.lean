import OMAStatements.S_oeis_a373317
import Mathlib

namespace OMA.Helpers

open OMA.S_oeis_a373317

def a3733U : List (List ℕ) :=
  [[], [15, 14, 5], [20, 23, 15], [20, 8, 18, 5, 5], [6, 15, 21, 18], [6, 9, 22, 5], [19, 9, 24],
   [19, 5, 22, 5, 14], [5, 9, 7, 8, 20], [14, 9, 14, 5], [20, 5, 14], [5, 12, 5, 22, 5, 14],
   [20, 23, 5, 12, 22, 5], [20, 8, 9, 18, 20, 5, 5, 14], [6, 15, 21, 18, 20, 5, 5, 14],
   [6, 9, 6, 20, 5, 5, 14], [19, 9, 24, 20, 5, 5, 14], [19, 5, 22, 5, 14, 20, 5, 5, 14],
   [5, 9, 7, 8, 20, 5, 5, 14], [14, 9, 14, 5, 20, 5, 5, 14]]

def a3733T : List (List ℕ) :=
  [[], [], [20, 23, 5, 14, 20, 25], [20, 8, 9, 18, 20, 25], [6, 15, 18, 20, 25], [6, 9, 6, 20, 25],
   [19, 9, 24, 20, 25], [19, 5, 22, 5, 14, 20, 25], [5, 9, 7, 8, 20, 25], [14, 9, 14, 5, 20, 25]]

def a3733H : List ℕ := [8, 21, 14, 4, 18, 5, 4]

/-- Numeric version of the triple spelling. -/
def a3733TN (n : ℕ) : List ℕ :=
  (if n / 100 = 0 then [] else a3733U[n / 100]! ++ a3733H) ++
    (if n % 100 < 20 then a3733U[n % 100]!
     else a3733T[n % 100 / 10]! ++ a3733U[n % 100 % 10]!)

theorem a3733_hU : ∀ k < 20, ranks (units[k]!) = a3733U[k]! := by decide +kernel

theorem a3733_hT : ∀ k < 10, ranks (tens[k]!) = a3733T[k]! := by decide +kernel

theorem a3733_hH : ranks ['h', 'u', 'n', 'd', 'r', 'e', 'd'] = a3733H := by decide +kernel

theorem a3733_triple_eq (n : ℕ) (hn : n < 1000) : triple n = a3733TN n := by
  unfold triple under100 a3733TN
  rw [a3733_hU (n / 100) (by omega), a3733_hH]
  congr 1
  split_ifs with h
  · exact a3733_hU _ h
  · rw [a3733_hT _ (by omega), a3733_hU _ (by omega)]

def a3733Chk (n : ℕ) (w : List ℕ) : Bool :=
  (List.range (w.length + 1)).any (fun i => Nat.dist (w.take i).sum (w.drop i).sum == n)

theorem a3733Chk_iff (n : ℕ) (w : List ℕ) : a3733Chk n w = true ↔ hasImbalance n w := by
  unfold a3733Chk hasImbalance
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨⟨i, hi⟩, h⟩
  · rintro ⟨i, h⟩
    exact ⟨i.val, i.isLt, h⟩

def a3733P (n : ℕ) : Bool := n == 0 || (a3733Chk n (a3733TN n) == terms.contains n)

theorem a3733_c0 : (List.range' 0 250).all a3733P = true := by decide +kernel
theorem a3733_c1 : (List.range' 250 250).all a3733P = true := by decide +kernel
theorem a3733_c2 : (List.range' 500 250).all a3733P = true := by decide +kernel
theorem a3733_c3 : (List.range' 750 250).all a3733P = true := by decide +kernel

theorem a3733_small (n : ℕ) (hn : n < 1000) : a3733P n = true := by
  have key : ∀ lo, (List.range' lo 250).all a3733P = true → lo ≤ n → n < lo + 250 →
      a3733P n = true := by
    intro lo h h1 h2
    rw [List.all_eq_true] at h
    exact h n (List.mem_range'_1.mpr ⟨h1, h2⟩)
  by_cases h0 : n < 250
  · exact key 0 a3733_c0 (by omega) (by omega)
  by_cases h1 : n < 500
  · exact key 250 a3733_c1 (by omega) (by omega)
  by_cases h2 : n < 750
  · exact key 500 a3733_c2 (by omega) (by omega)
  exact key 750 a3733_c3 (by omega) (by omega)

theorem a3733_tn_bound :
    (List.range 1000).all (fun m => decide ((a3733TN m).sum ≤ 314)) = true := by
  decide +kernel

theorem a3733_scale_bound :
    (List.range 22).all (fun i => decide ((ranks (scaleNames[i]!)).sum ≤ 216)) = true := by
  decide +kernel

theorem a3733_triple_le (m : ℕ) (hm : m < 1000) : (triple m).sum ≤ 314 := by
  have h := a3733_tn_bound
  rw [List.all_eq_true] at h
  have := h m (List.mem_range.mpr hm)
  rw [a3733_triple_eq m hm]
  simpa using this

theorem a3733_scale_le (extra : ℕ → List Char) (hx : ∀ i, (ranks (extra i)).sum ≤ 216) (i : ℕ) :
    (scale extra i).sum ≤ 216 := by
  unfold scale
  by_cases hi : i < 22
  · rw [if_pos hi]
    have h := a3733_scale_bound
    rw [List.all_eq_true] at h
    have := h i (List.mem_range.mpr hi)
    simpa using this
  · rw [if_neg hi]
    exact hx i

theorem a3733_spell_zero (extra : ℕ → List Char) (f i : ℕ) : spell extra f i 0 = [] := by
  induction f generalizing i with
  | zero => rfl
  | succ f ih => simp [spell, ih]

theorem a3733_spell_le (extra : ℕ → List Char) (hx : ∀ i, (ranks (extra i)).sum ≤ 216) (f : ℕ) :
    ∀ i m, (spell extra f i m).sum ≤ 530 * m := by
  induction f with
  | zero => intro i m; simp [spell]
  | succ f ih =>
    intro i m
    simp only [spell, List.sum_append]
    have h1 := ih (i + 1) (m / 1000)
    by_cases hm : m % 1000 = 0
    · rw [if_pos hm]
      simp only [List.sum_nil, add_zero]
      have : m / 1000 ≤ m := Nat.div_le_self m 1000
      omega
    · rw [if_neg hm, List.sum_append]
      have h2 := a3733_triple_le (m % 1000) (Nat.mod_lt _ (by norm_num))
      have h3 := a3733_scale_le extra hx i
      have : m / 1000 + 1 ≤ m := by omega
      omega

theorem a3733_dist_le (w : List ℕ) (i : ℕ) : Nat.dist (w.take i).sum (w.drop i).sum ≤ w.sum := by
  have h := List.sum_take_add_sum_drop w i
  unfold Nat.dist
  omega

end OMA.Helpers

open OMA.S_oeis_a373317 OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a373317.main := by
  intro extra hx fuel n hn hlt
  by_cases hs : n < 1000
  · rcases fuel with _ | f
    · simp at hlt; omega
    have hw : spell extra (f + 1) 0 n = triple n := by
      simp only [spell]
      rw [Nat.div_eq_of_lt hs, a3733_spell_zero, Nat.mod_eq_of_lt hs, if_neg (by omega)]
      simp [scale, scaleNames, ranks]
    rw [hw, ← a3733Chk_iff, a3733_triple_eq n hs]
    have := a3733_small n hs
    unfold a3733P at this
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with h0 | h0
    · omega
    · rw [h0]
      simp
  · have hnt : n ∉ terms := by
      intro h
      simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    simp only [hnt, iff_false]
    rintro ⟨i, hi⟩
    rcases fuel with _ | _ | f
    · simp at hlt; omega
    · simp at hlt; omega
    have hb : (spell extra (f + 1 + 1) 0 n).sum < n := by
      simp only [spell, List.sum_append]
      have h1 := a3733_spell_le extra hx f (0 + 1 + 1) (n / 1000 / 1000)
      have hA : (if n / 1000 % 1000 = 0 then ([] : List ℕ)
          else triple (n / 1000 % 1000) ++ scale extra (0 + 1)).sum ≤ 530 := by
        split
        · simp
        · rw [List.sum_append]
          have := a3733_triple_le (n / 1000 % 1000) (Nat.mod_lt _ (by norm_num))
          have := a3733_scale_le extra hx (0 + 1)
          omega
      have hB : (if n % 1000 = 0 then ([] : List ℕ)
          else triple (n % 1000) ++ scale extra 0).sum ≤ 314 := by
        split
        · simp
        · rw [List.sum_append]
          have h3 := a3733_triple_le (n % 1000) (Nat.mod_lt _ (by norm_num))
          have : scale extra 0 = [] := by simp [scale, scaleNames, ranks]
          rw [this]
          simpa using h3
      omega
    have := a3733_dist_le (spell extra (f + 1 + 1) 0 n) i.val
    omega
