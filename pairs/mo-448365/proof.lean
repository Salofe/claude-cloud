import OMAStatements.S_mo_448365

namespace OMA.Helpers
open OMA.S_mo_448365

theorem bundle448365_trivial {P G : Type} [Group G] [MulAction G P] (p : P → Unit) :
    TrivialOn (G := G) p (Empty.elim : Empty → Unit) := by
  have hE : IsEmpty (FiberProd p (Empty.elim : Empty → Unit)) :=
    ⟨fun w => w.val.1.elim⟩
  refine ⟨Equiv.equivOfIsEmpty _ _, fun w => (hE.false w).elim, fun g w => (hE.false w).elim⟩

end OMA.Helpers

open CategoryTheory OMA.S_mo_448365 OMA.Helpers in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448365.main) := by
  intro H
  have h := H ⊤ Unit Empty ℕˣ ℕ ℕ Empty.elim (fun _ => ()) (fun _ => ()) (fun _ => 0)
    GrothendieckTopology.top_covering (fun _ _ => rfl) (fun _ _ => rfl)
    (bundle448365_trivial _) (bundle448365_trivial _) (fun _ => rfl)
    (fun g x => by rw [Nat.units_eq_one g]; simp)
  have h01 : (0 : ℕ) = 1 := h.1 (a₁ := 0) (a₂ := 1) rfl
  exact absurd h01 (by norm_num)
