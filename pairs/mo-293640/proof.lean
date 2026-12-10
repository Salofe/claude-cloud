import OMAStatements.S_mo_293640

namespace OMA.Helpers

open OMA.S_mo_293640 MonoidAlgebra

theorem m293_zero (a : G → ℚ) : contraction 0 a = 0 := by
  funext h
  simp [contraction]

theorem m293_add (f g : ℚ[G]) (a : G → ℚ) :
    contraction (f + g) a = contraction f a + contraction g a := by
  funext h
  simp only [contraction, coeff_add, Pi.add_apply]
  rw [Finsupp.sum_add_index']
  · intro x; simp
  · intro x c d; ring

theorem m293_single (x : G) (r : ℚ) (a : G → ℚ) :
    contraction (single x r) a = fun h => r * a (x * h) := by
  funext h
  simp only [contraction, coeff_single]
  rw [Finsupp.sum_single_index]
  simp

theorem m293_fun_zero (g : ℚ[G]) : contraction g 0 = 0 := by
  funext h
  simp [contraction]

theorem m293_fun_add (g : ℚ[G]) (a b : G → ℚ) :
    contraction g (a + b) = contraction g a + contraction g b := by
  funext h
  simp only [contraction, Pi.add_apply, mul_add, Finsupp.sum_add]

end OMA.Helpers

open OMA.S_mo_293640 OMA.Helpers MonoidAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_293640.main := by
  refine ⟨fun f g a => ?_, ?_⟩
  · induction f using MonoidAlgebra.induction_linear generalizing a with
    | zero => rw [zero_mul, m293_zero]; exact (m293_fun_zero g).symm
    | add f1 f2 h1 h2 => rw [add_mul, m293_add, m293_add, m293_fun_add, h1, h2]
    | single x r =>
      induction g using MonoidAlgebra.induction_linear generalizing a with
      | zero => rw [mul_zero, m293_zero, m293_zero]
      | add g1 g2 h1 h2 => rw [mul_add, m293_add, m293_add, h1, h2]
      | single y s =>
        rw [single_mul_single, m293_single, m293_single, m293_single]
        funext h
        simp only [mul_assoc]
        ring
  · let σ : G := Equiv.swap 0 1
    let τ : G := Equiv.swap 1 2
    refine ⟨single σ 1, single τ 1, fun h => if h = σ * τ then 1 else 0, fun heq => ?_⟩
    have := congrFun heq 1
    rw [single_mul_single, m293_single, m293_single, m293_single] at this
    simp only [mul_one, one_mul] at this
    have hne : τ * σ ≠ σ * τ := by decide
    simp [hne] at this
