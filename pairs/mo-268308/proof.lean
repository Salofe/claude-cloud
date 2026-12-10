import OMAStatements.S_mo_268308

namespace OMA.Helpers

open OMA.S_mo_268308

theorem quiv268308_transport_rebase {V : Type} [Quiver V] (d : V → ℕ) (A : Rep d)
    (g : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ) {i j : V} (p : Quiver.Path i j) :
    transport d (rebase d A g) p = (g j).val * transport d A p * (g i)⁻¹.val := by
  induction p with
  | nil => simp [transport]
  | cons p e ih =>
    simp only [transport, rebase, ih]
    rw [Matrix.mul_assoc ((g _).val * A e), ← Matrix.mul_assoc ((g _)⁻¹.val),
      ← Matrix.mul_assoc ((g _)⁻¹.val), Units.inv_mul, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_268308.main := by
  intro V _ d A g v p _ _
  rw [OMA.Helpers.quiv268308_transport_rebase]
  unfold OMA.S_mo_268308.spectral
  rw [Matrix.coe_units_inv, Matrix.charpoly_units_conj]
