import OMAStatements.S_mo_139549
import Mathlib

/-! Random-walk size estimator. `law` of a list of length `L` has total mass `1` and mean
`L + 1` (induction). A plan from `{start}` adds one new vertex per step and stops only when the
frontier is empty, which for a connected graph means every vertex is visited; so its length is
`card V - 1`. Existence: extend by any frontier vertex while one exists (strong induction on the
number of unvisited vertices). -/

namespace OMA.Helpers

open OMA.S_mo_139549

theorem walk139549_mass (l : List (ℚ × ℕ)) :
    ((l.map fun x : ℚ × ℕ => (x.1 / 2, 1 + 2 * x.2)).map Prod.fst).sum = (l.map Prod.fst).sum / 2 := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons] at *; rw [ih]; ring

theorem walk139549_mean (l : List (ℚ × ℕ)) :
    ((l.map fun x : ℚ × ℕ => (x.1 / 2, 1 + 2 * x.2)).map fun x : ℚ × ℕ => x.1 * (x.2 : ℚ)).sum =
      (l.map Prod.fst).sum / 2 + (l.map fun x : ℚ × ℕ => x.1 * (x.2 : ℚ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons] at *
    rw [ih]; push_cast; ring

theorem walk139549_law {α : Type*} (l : List α) :
    ((law l).map Prod.fst).sum = 1 ∧
      ((law l).map fun x : ℚ × ℕ => x.1 * (x.2 : ℚ)).sum = l.length + 1 := by
  induction l with
  | nil => simp [law]
  | cons a l ih =>
    have e : (law (a :: l)) = (1/2, 1) :: (law l).map (fun x : ℚ × ℕ => (x.1 / 2, 1 + 2 * x.2)) := by
      simp only [law]
    rw [e]
    simp only [List.map_cons, List.sum_cons]
    rw [walk139549_mass, walk139549_mean, ih.1, ih.2]
    constructor
    · norm_num
    · simp only [List.length_cons]; push_cast; ring

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem walk139549_closed (G : SimpleGraph V) (hG : G.Connected) (s : Finset V)
    (hs : s.Nonempty) (h : ∀ v, ¬ Frontier G s v) : s = Finset.univ := by
  obtain ⟨u, hu⟩ := hs
  ext w
  simp only [Finset.mem_univ, iff_true]
  obtain ⟨p⟩ := hG.preconnected u w
  induction p with
  | nil => exact hu
  | cons hadj p ih =>
    rename_i a b c
    apply ih
    by_contra hb
    exact h b ⟨hb, a, hu, hadj⟩

theorem walk139549_len (G : SimpleGraph V) (hG : G.Connected) :
    ∀ (vs : List V) (s : Finset V), s.Nonempty → Plan G s vs → s.card + vs.length = Fintype.card V := by
  intro vs
  induction vs with
  | nil =>
    intro s hs hp
    simp only [Plan] at hp
    rw [walk139549_closed G hG s hs hp, Finset.card_univ]; simp
  | cons v vs ih =>
    intro s hs hp
    simp only [Plan] at hp
    have h1 := ih (insert v s) (Finset.insert_nonempty v s) hp.2
    rw [Finset.card_insert_of_notMem hp.1.1] at h1
    simp only [List.length_cons]; omega

theorem walk139549_exists (G : SimpleGraph V) :
    ∀ (k : ℕ) (s : Finset V), Fintype.card V - s.card = k → ∃ vs, Plan G s vs := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s hk
    by_cases h : ∃ v, Frontier G s v
    · obtain ⟨v, hv⟩ := h
      have hc : (insert v s).card = s.card + 1 := Finset.card_insert_of_notMem hv.1
      have hle : (insert v s).card ≤ Fintype.card V := Finset.card_le_univ _
      obtain ⟨vs, hvs⟩ := ih (Fintype.card V - (insert v s).card) (by omega) (insert v s) rfl
      exact ⟨v :: vs, hv, hvs⟩
    · push_neg at h
      exact ⟨[], h⟩

end OMA.Helpers

open OMA.Helpers OMA.S_mo_139549 in
theorem OMA.solution : type_of% @OMA.S_mo_139549.main := by
  intro V _ _ G hG start
  refine ⟨walk139549_exists G _ {start} rfl, fun vs hvs => ?_⟩
  obtain ⟨h1, h2⟩ := walk139549_law vs
  refine ⟨h1, ?_⟩
  rw [h2]
  have := walk139549_len G hG vs {start} (Finset.singleton_nonempty _) hvs
  rw [Finset.card_singleton] at this
  have : (vs.length : ℚ) + 1 = (Fintype.card V : ℚ) := by exact_mod_cast (by omega : vs.length + 1 = Fintype.card V)
  exact this
