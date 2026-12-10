import OMAStatements.S_oeis_a176042

namespace OMA.Helpers

open OMA.S_oeis_a176042

/-- One coin-change pass: from the row for `hi - 1` (increasing order) build the row for `hi`
in reversed order. -/
def a176042Step (hi : ℕ) (prev : List ℕ) : List ℕ :=
  prev.foldl (fun acc p => (p + if hi ≤ acc.length then acc.getD (hi - 1) 0 else 0) :: acc) []

def a176042Base (S : ℕ) : List ℕ := (List.range (S + 1)).map (fun s => if s = 0 then 1 else 0)

/-- `a176042Rows hi S` lists the counts for sums `0, ..., S`. -/
def a176042Rows : ℕ → ℕ → List ℕ
  | 0, S => a176042Base S
  | h + 1, S => if h + 1 < 3 then a176042Base S else (a176042Step (h + 1) (a176042Rows h S)).reverse

theorem a176042_cnt_small (hi s : ℕ) (h : hi < 3) : cnt hi s = if s = 0 then 1 else 0 := by
  rw [cnt]
  by_cases hs : s = 0
  · simp [hs]
  · simp [hs, h]

theorem a176042_cnt_rec (hi s : ℕ) (h : 3 ≤ hi) :
    cnt hi s = cnt (hi - 1) s + (if hi ≤ s then cnt hi (s - hi) else 0) := by
  by_cases hs : s = 0
  · subst hs
    rw [cnt, cnt]
    simp
    omega
  · rw [cnt]
    simp only [hs, if_false, show ¬ hi < 3 by omega]
    by_cases hlt : s < hi
    · simp [hlt, show ¬ hi ≤ s by omega]
    · simp [hlt, show hi ≤ s by omega]

theorem a176042_getD_rev (g : ℕ → ℕ) (k i : ℕ) (hi : i < k) :
    ((List.range k).map g).reverse.getD i 0 = g (k - 1 - i) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by simpa using hi)]
  simp [List.getElem?_map, List.getElem?_range (show k - 1 - i < k by omega)]

theorem a176042_fold (h : ℕ) (hh : 3 ≤ h + 1) :
    ∀ k : ℕ, ((List.range k).map (cnt h)).foldl
      (fun acc p => (p + if h + 1 ≤ acc.length then acc.getD (h + 1 - 1) 0 else 0) :: acc) [] =
      ((List.range k).map (cnt (h + 1))).reverse := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih, List.map_append, List.reverse_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      List.length_reverse, List.length_map, List.length_range]
    congr 1
    rw [a176042_cnt_rec (h + 1) k hh, Nat.add_sub_cancel]
    congr 1
    by_cases hk : h + 1 ≤ k
    · rw [if_pos hk, if_pos hk, a176042_getD_rev _ _ _ (by omega)]
      congr 1
      omega
    · rw [if_neg hk, if_neg hk]

theorem a176042_rows (S : ℕ) : ∀ hi, a176042Rows hi S = (List.range (S + 1)).map (cnt hi) := by
  intro hi
  induction hi with
  | zero =>
    simp only [a176042Rows, a176042Base]
    exact List.map_congr_left fun s _ => (a176042_cnt_small 0 s (by norm_num)).symm
  | succ h ih =>
    simp only [a176042Rows]
    split_ifs with h3
    · simp only [a176042Base]
      exact List.map_congr_left fun s _ => (a176042_cnt_small (h + 1) s h3).symm
    · rw [ih, a176042Step, a176042_fold h (by omega), List.reverse_reverse]

theorem a176042_eval (hi S : ℕ) : cnt hi S = (a176042Rows hi S).getD S 0 := by
  rw [a176042_rows, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega)]
  rfl

theorem a176042_a (n : ℕ) : a n = if n % 2 = 1 then (a176042Rows n (n * (n - 1) / 2)).getD (n * (n - 1) / 2) 0
    else (a176042Rows n (n * (n - 2) / 2)).getD (n * (n - 2) / 2) 0 := by
  rw [a, a176042_eval, a176042_eval]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a176042.main := by
  simp only [OMA.Helpers.a176042_a]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
