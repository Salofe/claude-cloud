import OMAStatements.S_mo_263006

open OMA.S_mo_263006

namespace OMA.Helpers

theorem oct263006_block_id (b : Module.Basis (Fin 8) ℝ Oct) (i j : Fin 8) (hij : i ≠ j) (a : ℝ)
    (h : block (LinearEquiv.refl ℝ Oct) a (b i) (b j)) : Real.cos a = 1 ∧ Real.sin a = 0 := by
  have h1 := congrArg (fun v => b.repr v i) h.1
  have h2 := congrArg (fun v => b.repr v j) h.1
  simp [Finsupp.single_apply, hij, hij.symm] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

end OMA.Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263006.main) := by
  intro h
  have haut : IsAut (LinearEquiv.refl ℝ Oct) := ⟨rfl, fun _ _ => rfl⟩
  obtain ⟨b, p, q, r, -, -, -, -, -, -, -, hsum, -, hp, hq, hr⟩ := h _ haut
  obtain ⟨cp, sp⟩ := OMA.Helpers.oct263006_block_id b 2 3 (by decide) p hp
  obtain ⟨cq, sq⟩ := OMA.Helpers.oct263006_block_id b 4 5 (by decide) q hq
  obtain ⟨cr, sr⟩ := OMA.Helpers.oct263006_block_id b 6 7 (by decide) r hr
  have hc : Real.cos (p + q + r) = 1 := by
    rw [Real.cos_add, Real.cos_add, Real.sin_add, cp, cq, cr, sp, sq, sr]; ring
  rw [hsum, Real.cos_pi] at hc
  norm_num at hc
