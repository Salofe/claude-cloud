import OMAStatements.S_mo_132842

namespace OMA.Helpers

theorem spec132842_scalar (n : ℕ) (hn : 0 < n) (k : ℂ) :
    spectrum ℂ (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) k) = {k} := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact spectrum.scalar_eq k

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_132842.main := by
  intro n hn
  have h1 : spectrum ℂ (1 : Matrix (Fin n) (Fin n) ℂ) = {1} := by
    simpa using OMA.Helpers.spec132842_scalar n hn 1
  have h2 : spectrum ℂ (-1 : Matrix (Fin n) (Fin n) ℂ) = {-1} := by
    simpa using OMA.Helpers.spec132842_scalar n hn (-1)
  have hne : ({1} : Set ℂ) ≠ {-1} := by
    intro h
    have : (1 : ℂ) ∈ ({-1} : Set ℂ) := h ▸ rfl
    norm_num at this
  refine ⟨1, 1, -1, one_mem _, ⟨one_mem _, fun j => ⟨1, by simp⟩⟩,
    ⟨by rw [Matrix.mem_unitaryGroup_iff]; simp, fun j => ⟨1, by simp⟩⟩, ?_, h1, h2, by rw [h1, h2]; exact hne⟩
  intro h
  rw [h] at h1
  exact hne (h1.symm.trans h2)
