import OMAStatements.S_mo_394958

open OMA.S_mo_394958 in
theorem OMA.solution : type_of% @OMA.S_mo_394958.main := by
  intro G E X _ _ _ q s _ _ a _ p _ hc u v t hu hv ht
  obtain ⟨β, hβ⟩ : ∃ β : G → p.ker, ∀ x, (β x : X) = t x * (v x * u x)⁻¹ :=
    ⟨fun x => ⟨t x * (v x * u x)⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, ht, hv, hu, mul_inv_cancel]⟩,
      fun x => rfl⟩
  refine ⟨β, fun g h => ?_⟩
  have hw : u g * u h * (u (g * h))⁻¹ ∈ p.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, hu, hu, hu, ← map_mul, mul_inv_cancel]
  obtain ⟨w, hwk, huh⟩ : ∃ w : X, w ∈ p.ker ∧ u h = (u g)⁻¹ * w * u (g * h) :=
    ⟨_, hw, by group⟩
  have hwc : ∀ y : X, w * y = y * w := fun y => hc ⟨w, hwk⟩ y
  have ht' : ∀ x, t x = (β x : X) * (v x * u x) := fun x => by
    rw [hβ]
    group
  have hB2 : ∀ y : X, (β h : X) * y = y * β h := hc (β h)
  have hB3 : ∀ y : X, ((β (g * h) : X))⁻¹ * y = y * (β (g * h) : X)⁻¹ := hc (β (g * h))⁻¹
  unfold fac
  beta_reduce
  rw [ht' g, ht' h, ht' (g * h), huh]
  generalize (β g : X) = B1 at *
  generalize (β h : X) = B2 at *
  generalize (β (g * h) : X) = B3 at *
  calc _ = B1 * (v g * u g * B2) * v h * (u g)⁻¹ * (w * ((v (g * h))⁻¹ * B3⁻¹) * w⁻¹) := by group
    _ = B1 * (B2 * (v g * u g)) * v h * (u g)⁻¹ * ((v (g * h))⁻¹ * B3⁻¹) := by
        rw [← hB2, hwc, mul_inv_cancel_right]
    _ = B1 * (B2 * (v g * u g)) * v h * (u g)⁻¹ * (B3⁻¹ * (v (g * h))⁻¹) := by rw [hB3]
    _ = B1 * B2 * ((v g * u g * v h * (u g)⁻¹) * B3⁻¹) * (v (g * h))⁻¹ := by group
    _ = B1 * B2 * (B3⁻¹ * (v g * u g * v h * (u g)⁻¹)) * (v (g * h))⁻¹ := by rw [hB3]
    _ = _ := by group
