import OMAStatements.S_mo_272126
import Mathlib


theorem OMA.solution : type_of% @OMA.S_mo_272126.main := by
  intro E _ _ F V a b hb r hr hm h1 hF ha
  -- image of a basis vector under r
  have hrb : ∀ k : Fin 4 × Fin 4, r (F ^ k.1.val * a ^ k.2.val) = (a ^ 4) ^ k.2.val * V ^ k.1.val := by
    intro k
    have hpow : ∀ (x : E) (n : ℕ), r (x ^ n) = r x ^ n := by
      intro x n
      induction n with
      | zero => simpa using h1
      | succ n ih => rw [pow_succ, hm, ih, ← pow_succ']
    rw [hm, hpow, hpow, hF, ha]
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx
    have hx2 : x = (1 / 2 : ℚ) • (x + r x) := by
      rw [hx, ← two_smul ℚ x, smul_smul]; norm_num
    rw [hx2]
    apply Submodule.smul_mem
    have hsum := b.sum_repr x
    rw [← hsum, map_sum]
    rw [← Finset.sum_add_distrib]
    apply Submodule.sum_mem
    intro k _
    rw [map_smul, ← smul_add, hb k, hrb k]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply]
    rw [map_add, hrb k]
    have : r ((a ^ 4) ^ k.2.val * V ^ k.1.val) = F ^ k.1.val * a ^ k.2.val := by
      rw [← hrb k, hr]
    rw [this, add_comm, sub_self]
