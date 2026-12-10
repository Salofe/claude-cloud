import OMAStatements.S_mo_138698
import Mathlib

/-! The chain condition is common to both sides, so it suffices that no exact zero cycle exists iff
the infimum of the cycle maxima is positive. A zero cycle has maximum `0`, so a positive infimum
excludes it. Conversely, if the infimum is `0`, every finite set of edge conditions `≤ ε` is
realized by a cycle with maximum below `ε`, and countable saturation realizes all of them with
bound `0`, giving a zero cycle. -/

open OMA.S_mo_138698

theorem OMA.solution : type_of% @OMA.S_mo_138698.main := by
  intro A _ F val hsat n hn φ edge hedge
  have h0 : 0 < n := by omega
  have key : ∀ h : 0 < n, (¬ ∃ x : Fin n → A, ∀ i, (φ (x i) (x (finRotate n i)) : ℝ) = 0) ↔
      0 < sInf (Set.range (cycleMax h φ)) := by
    intro h
    have : NeZero n := ⟨Nat.ne_of_gt h⟩
    have le_cm : ∀ (x : Fin n → A) i, (φ (x i) (x (finRotate n i)) : ℝ) ≤ cycleMax h φ x :=
      fun x i => by
        unfold cycleMax
        exact Finset.le_max' _ _ (Finset.mem_image_of_mem
          (fun i : Fin n => (φ (x i) (x (finRotate n i)) : ℝ)) (Finset.mem_univ i))
    have cm_le : ∀ (x : Fin n → A) (c : ℝ), (∀ i, (φ (x i) (x (finRotate n i)) : ℝ) ≤ c) →
        cycleMax h φ x ≤ c := by
      intro x c hc
      unfold cycleMax
      refine Finset.max'_le _ _ _ (fun y hy => ?_)
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact hc i
    have cm_nonneg : ∀ x : Fin n → A, 0 ≤ cycleMax h φ x :=
      fun x => le_trans (φ (x 0) (x (finRotate n 0))).2.1 (le_cm x 0)
    have hbdd : BddBelow (Set.range (cycleMax h φ)) := ⟨0, by
      rintro _ ⟨x, rfl⟩; exact cm_nonneg x⟩
    have hne : (Set.range (cycleMax h φ)).Nonempty :=
      ⟨_, ⟨fun _ => Classical.arbitrary A, rfl⟩⟩
    have hinf0 : 0 ≤ sInf (Set.range (cycleMax h φ)) :=
      le_csInf hne (by rintro _ ⟨x, rfl⟩; exact cm_nonneg x)
    constructor
    · intro hnz
      by_contra hle
      have hz : sInf (Set.range (cycleMax h φ)) = 0 := le_antisymm (not_lt.mp hle) hinf0
      obtain ⟨x, hx⟩ := hsat n (fun k => edge ⟨k % n, Nat.mod_lt _ h⟩) (fun _ => 0) (by
        intro s ε hε
        obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_csInf_lt hne (show sInf _ < 0 + ε by
          rw [hz]; linarith)
        refine ⟨x, fun k _ => ?_⟩
        beta_reduce
        rw [hedge]
        exact le_trans (le_cm x _) hx.le)
      apply hnz
      refine ⟨x, fun i => le_antisymm ?_ (φ (x i) (x (finRotate n i))).2.1⟩
      have := hx i.val
      have e : (⟨i.val % n, Nat.mod_lt _ h⟩ : Fin n) = i := Fin.ext (Nat.mod_eq_of_lt i.2)
      beta_reduce at this
      rw [e, hedge] at this
      exact this
    · rintro hpos ⟨x, hx⟩
      have h1 : cycleMax h φ x ≤ 0 := cm_le x 0 (fun i => (hx i).le)
      have h2 : sInf (Set.range (cycleMax h φ)) ≤ cycleMax h φ x := csInf_le hbdd ⟨x, rfl⟩
      linarith
  exact exists_congr (fun _ => and_congr_right (fun _ => key _))
