import OMAStatements.S_mo_59245

namespace OMA.Helpers
open OMA.S_mo_59245 UpperHalfPlane

theorem lvl59245_slash_sum (k : ℤ) (g : GL (Fin 2) ℝ)
    (hg : 0 < (Matrix.GeneralLinearGroup.det g : ℝ)) {n : ℕ} (f : Fin n → ℍ → ℂ) (c : Fin n → ℂ) :
    sl k g (∑ i, c i • f i) = ∑ i, c i • sl k g (f i) := by
  unfold sl
  rw [SlashAction.sum_slash]
  apply Finset.sum_congr rfl
  intro i _
  rw [ModularForm.smul_slash]
  congr 1
  unfold σ
  rw [if_pos hg]
  rfl

end OMA.Helpers

open OMA.S_mo_59245 OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_59245.main := by
  intro H K hHK hdet R hRK hcov k n f hf c
  have hsub : ∀ r, 0 < (Matrix.GeneralLinearGroup.det r : ℝ) →
      ∑ i, c i • (sl k r (f i) - f i) = sl k r (∑ i, c i • f i) - ∑ i, c i • f i := by
    intro r hr
    rw [lvl59245_slash_sum k r hr, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_sub]
  constructor
  · intro hK r hr
    rw [hsub r (hdet r (hRK r hr)), hK r (hRK r hr), sub_self]
  · intro hR g hg
    obtain ⟨h, hh, r, hr, rfl⟩ := hcov g hg
    have hHle : H ≤ K := hHK.le
    have hFh : sl k h (∑ i, c i • f i) = ∑ i, c i • f i := by
      rw [lvl59245_slash_sum k h (hdet h (hHle hh))]
      apply Finset.sum_congr rfl
      intro i _
      rw [hf i h hh]
    have hFr : sl k r (∑ i, c i • f i) = ∑ i, c i • f i := by
      have := hR r hr
      rw [hsub r (hdet r (hRK r hr))] at this
      exact sub_eq_zero.mp this
    unfold sl at hFh hFr ⊢
    rw [SlashAction.slash_mul, hFh, hFr]
