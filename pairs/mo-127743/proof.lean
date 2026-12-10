import OMAStatements.S_mo_127743

namespace OMA.Helpers

open OMA.S_mo_127743

theorem mo127743_comp (U : Set ℂ) (A B C M N : ℂ → Mat) (hM : Intertwines U A B M)
    (hN : Intertwines U B C N) : Intertwines U A C (fun z => N z * M z) := by
  intro z hz i j
  have hs : HasDerivAt (fun t => ∑ k, N t i k * M t k j)
      (∑ k, ((C z * N z - N z * B z) i k * M z k j + N z i k * (B z * M z - M z * A z) k j)) z :=
    HasDerivAt.fun_sum fun k _ => (hN z hz i k).mul (hM z hz k j)
  have hmat : (C z * N z - N z * B z) * M z + N z * (B z * M z - M z * A z) =
      C z * (N z * M z) - N z * M z * A z := by
    simp only [sub_mul, mul_sub, Matrix.mul_assoc]
    abel
  have hent : ∑ k, ((C z * N z - N z * B z) i k * M z k j + N z i k * (B z * M z - M z * A z) k j) =
      (C z * (N z * M z) - N z * M z * A z) i j := by
    rw [← hmat, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  rw [hent] at hs
  simpa [Matrix.mul_apply] using hs

theorem mo127743_horiz (U : Set ℂ) (A B M : ℂ → Mat) (hM : Intertwines U A B M)
    (y : ℂ → Fin 2 → ℂ) (hy : Horizontal U A y) :
    Horizontal U B (fun z => (M z).mulVec (y z)) := by
  intro z hz i
  have hs : HasDerivAt (fun t => ∑ k, M t i k * y t k)
      (∑ k, ((B z * M z - M z * A z) i k * y z k + M z i k * (A z).mulVec (y z) k)) z :=
    HasDerivAt.fun_sum fun k _ => (hM z hz i k).mul (hy z hz k)
  have hvec : (B z * M z - M z * A z).mulVec (y z) + (M z).mulVec ((A z).mulVec (y z)) =
      (B z).mulVec ((M z).mulVec (y z)) := by
    rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    abel
  have hent : ∑ k, ((B z * M z - M z * A z) i k * y z k + M z i k * (A z).mulVec (y z) k) =
      (B z).mulVec ((M z).mulVec (y z)) i := by
    rw [← hvec, Pi.add_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
      ← Finset.sum_add_distrib]
  rw [hent] at hs
  simpa [Matrix.mulVec, dotProduct] using hs

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_127743.main := by
  intro U A B C M N
  refine ⟨?_, fun hM hN => OMA.Helpers.mo127743_comp U A B C M N hM hN,
    fun hM y hy => OMA.Helpers.mo127743_horiz U A B M hM y hy⟩
  intro z _ i j
  simpa using hasDerivAt_const z ((1 : OMA.S_mo_127743.Mat) i j)
