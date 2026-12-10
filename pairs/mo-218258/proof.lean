import OMAStatements.S_mo_218258
import Mathlib

namespace OMA.Helpers

open SimpleGraph

/-- The cube graph `Q₃` on `Fin 8`: vertices differ in exactly one bit. -/
def m218Q : SimpleGraph (Fin 8) where
  Adj i j := i.val ^^^ j.val = 1 ∨ i.val ^^^ j.val = 2 ∨ i.val ^^^ j.val = 4
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel m218Q.Adj := fun i j =>
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- The Wagner graph (Möbius ladder on 8 vertices). -/
def m218W : SimpleGraph (Fin 8) where
  Adj i j := (j.val + 8 - i.val) % 8 = 1 ∨ (j.val + 8 - i.val) % 8 = 7 ∨
    (j.val + 8 - i.val) % 8 = 4
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel m218W.Adj := fun i j =>
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

theorem m218_e2 {Γ : SimpleGraph (Fin 8)} {u v : Fin 8} (m : Fin 8) (hne : u ≠ v)
    (hna : ¬ Γ.Adj u v) (h1 : Γ.Adj u m) (h2 : Γ.Adj v m) : Γ.edist u v = 2 :=
  edist_eq_two_iff.mpr ⟨hne, hna, ⟨m, (mem_commonNeighbors Γ).mpr ⟨h1, h2⟩⟩⟩

def m218dQ : Fin 8 → ℕ := ![0, 1, 1, 2, 1, 2, 2, 3]
def m218dW : Fin 8 → ℕ := ![0, 1, 2, 2, 1, 2, 2, 1]

theorem m218_tableQ (w : Fin 8) : m218Q.edist 0 w = (m218dQ w : ℕ∞) := by
  fin_cases w
  · simp [m218dQ]
  · exact (edist_eq_one_iff_adj.mpr (by decide)).trans (by simp [m218dQ])
  · exact (edist_eq_one_iff_adj.mpr (by decide)).trans (by simp [m218dQ])
  · exact (m218_e2 1 (by decide) (by decide) (by decide) (by decide)).trans (by simp [m218dQ])
  · exact (edist_eq_one_iff_adj.mpr (by decide)).trans (by simp [m218dQ])
  · exact (m218_e2 1 (by decide) (by decide) (by decide) (by decide)).trans (by simp [m218dQ])
  · exact (m218_e2 2 (by decide) (by decide) (by decide) (by decide)).trans (by simp [m218dQ])
  · have hlt : 2 < m218Q.edist 0 7 := by
      refine two_lt_edist_iff.mpr ⟨by decide, by decide, ?_⟩
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro m hm
      rw [mem_commonNeighbors m218Q] at hm
      revert hm
      fin_cases m <;> decide
    have hle : m218Q.edist 0 7 ≤ 3 := by
      refine (edist_le (Walk.cons (v := 1) (by decide) (Walk.cons (v := 3) (by decide)
        (Walk.cons (by decide) (Walk.nil (G := m218Q) (u := 7)))))).trans ?_
      simp
    show m218Q.edist 0 7 = ((3 : ℕ) : ℕ∞)
    refine le_antisymm (by exact_mod_cast hle) ?_
    rw [show ((3 : ℕ) : ℕ∞) = 2 + 1 by norm_num]
    exact Order.add_one_le_of_lt hlt

theorem m218_tableW (w : Fin 8) : m218W.edist 0 w = (m218dW w : ℕ∞) := by
  fin_cases w
  · simp [m218dW]
  · exact (edist_eq_one_iff_adj.mpr (by decide)).trans (by simp [m218dW])
  · exact (m218_e2 1 (by decide) (by decide) (by decide) (by decide)).trans (by simp [m218dW])
  · exact (m218_e2 4 (by decide) (by decide) (by decide) (by decide)).trans (by simp [m218dW])
  · exact (edist_eq_one_iff_adj.mpr (by decide)).trans (by simp [m218dW])
  · exact (m218_e2 4 (by decide) (by decide) (by decide) (by decide)).trans (by simp [m218dW])
  · exact (m218_e2 7 (by decide) (by decide) (by decide) (by decide)).trans (by simp [m218dW])
  · exact (edist_eq_one_iff_adj.mpr (by decide)).trans (by simp [m218dW])

theorem m218_layer {Γ : SimpleGraph (Fin 8)} (d : Fin 8 → ℕ)
    (T : ∀ w, Γ.edist 0 w = (d w : ℕ∞)) (k : ℕ) :
    OMA.S_mo_218258.layerSize Γ 0 k = (Finset.univ.filter fun w => d w = k).card := by
  unfold OMA.S_mo_218258.layerSize
  have : {w | Γ.edist 0 w = k} = ↑(Finset.univ.filter fun w => d w = k) := by
    ext w; simp [T]
  rw [this, Set.ncard_coe_finset]

theorem m218_conn {Γ : SimpleGraph (Fin 8)} (d : Fin 8 → ℕ)
    (T : ∀ w, Γ.edist 0 w = (d w : ℕ∞)) : Γ.Connected := by
  have hr : ∀ w, Γ.Reachable 0 w := fun w =>
    reachable_of_edist_ne_top (by rw [T]; exact ENat.natCast_ne_top _)
  exact ⟨fun u v => (hr u).symm.trans (hr v)⟩

theorem m218_deg {Γ : SimpleGraph (Fin 8)} [DecidableRel Γ.Adj] (v : Fin 8)
    (h : Γ.degree v = 3) : (Γ.neighborSet v).ncard = 3 := by
  rw [← h, ← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_218258.main := by
  refine ⟨m218Q, m218W, m218_conn _ m218_tableQ, m218_conn _ m218_tableW,
    fun v => m218_deg v (by revert v; decide), fun v => m218_deg v (by revert v; decide),
    ?_, ?_, ?_, ?_⟩
  · rw [m218_layer _ m218_tableQ]; decide
  · rw [m218_layer _ m218_tableW]; decide
  · intro k
    rw [m218_layer _ m218_tableQ]
    rcases Nat.lt_or_ge k 4 with hk | hk
    · interval_cases k <;> decide
    · have : (Finset.univ.filter fun w => m218dQ w = k) = ∅ := by
        apply Finset.filter_false_of_mem
        intro w _ hw
        have hb : ∀ w, m218dQ w < 4 := by decide
        have := hb w
        omega
      rw [this]; simp
  · intro k
    rw [m218_layer _ m218_tableW]
    rcases Nat.lt_or_ge k 3 with hk | hk
    · interval_cases k <;> decide
    · have : (Finset.univ.filter fun w => m218dW w = k) = ∅ := by
        apply Finset.filter_false_of_mem
        intro w _ hw
        have hb : ∀ w, m218dW w < 3 := by decide
        have := hb w
        omega
      rw [this]; simp
