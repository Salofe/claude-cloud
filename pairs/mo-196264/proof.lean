import OMAStatements.S_mo_196264

namespace OMA.Helpers

open OMA.S_mo_196264

theorem m196_spec {G : Type*} [CommGroup G] {T : Type*} [MulAction G T]
    (hT : ∀ y z : T, ∃! g : G, g • y = z) (y z : T) :
    coordinate hT y z • y = z :=
  (Classical.choose_spec (hT y z)).1

theorem m196_uniq {G : Type*} [CommGroup G] {T : Type*} [MulAction G T]
    (hT : ∀ y z : T, ∃! g : G, g • y = z) (y z : T) (g : G) (hg : g • y = z) :
    g = coordinate hT y z :=
  (Classical.choose_spec (hT y z)).2 g hg

end OMA.Helpers

open OMA.S_mo_196264 OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_196264.main := by
  intro G _ T _ Γ _ _ _ hT
  have hself : ∀ y : T, coordinate hT y y = 1 := fun y => (m196_uniq hT y y 1 (one_smul G y)).symm
  have hshift : ∀ (y z : T) (σ : Γ), coordinate hT y (σ • y) = coordinate hT z (σ • z) := by
    intro y z σ
    apply m196_uniq
    have hc : coordinate hT y z • y = z := m196_spec hT y z
    have hg : coordinate hT y (σ • y) • y = σ • y := m196_spec hT y (σ • y)
    calc coordinate hT y (σ • y) • z
        = coordinate hT y (σ • y) • (coordinate hT y z • y) := by rw [hc]
      _ = coordinate hT y z • (coordinate hT y (σ • y) • y) := by
          rw [smul_smul, smul_smul, mul_comm]
      _ = coordinate hT y z • (σ • y) := by rw [hg]
      _ = σ • (coordinate hT y z • y) := (smul_comm σ (coordinate hT y z) y).symm
      _ = σ • z := by rw [hc]
  refine ⟨fun y σ => by rw [hself, hself, inv_one, one_mul], hshift, fun y => ?_⟩
  refine ⟨{ toFun := fun σ => coordinate hT y (σ • y)
            map_one' := by simp only [one_smul]; exact hself y
            map_mul' := ?_ }, fun σ => rfl⟩
  intro σ τ
  show coordinate hT y ((σ * τ) • y) = coordinate hT y (σ • y) * coordinate hT y (τ • y)
  symm
  apply m196_uniq
  have ha : coordinate hT y (τ • y) • y = τ • y := m196_spec hT y (τ • y)
  have hb : coordinate hT y (σ • y) • y = σ • y := m196_spec hT y (σ • y)
  calc (coordinate hT y (σ • y) * coordinate hT y (τ • y)) • y
      = coordinate hT y (τ • y) • (coordinate hT y (σ • y) • y) := by rw [mul_comm, mul_smul]
    _ = coordinate hT y (τ • y) • (σ • y) := by rw [hb]
    _ = σ • (coordinate hT y (τ • y) • y) := (smul_comm σ (coordinate hT y (τ • y)) y).symm
    _ = σ • (τ • y) := by rw [ha]
    _ = (σ * τ) • y := (mul_smul σ τ y).symm
