import OMAStatements.S_mo_260730
import Mathlib

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_260730.main := by
  intro h
  let k := AlgebraicClosure (ZMod 3)
  let f : MvPolynomial (Fin 3) k := X 0 * X 1 ^ 3 + X 2 ^ 3
  have h3 : (3 : k) = 0 := CharP.cast_eq_zero k 3
  have hd0 : pderiv 0 f = X 1 ^ 3 := by
    simp [f, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
  have hd1 : pderiv 1 f = X 0 * (3 * X 1 ^ 2) := by
    simp [f, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
  have hd2 : pderiv 2 f = 3 * X 2 ^ 2 := by
    simp [f, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X]
  have hne : ∃ i, pderiv i f ≠ 0 :=
    ⟨0, by rw [hd0]; exact pow_ne_zero _ (X_ne_zero 1)⟩
  obtain ⟨g, hg0, hg⟩ := h k f hne
  obtain ⟨y, hy⟩ : ∃ y : k, g.eval y ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hg0 (Polynomial.funext (by simpa using hall))
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq y (by norm_num : 0 < 3)
  let a : Fin 3 → k := ![0, 0, c]
  have hfa : eval a f = y := by simp [f, a, hc]
  obtain ⟨i, hi⟩ := hg a (by rw [hfa]; exact hy)
  fin_cases i
  · rw [show ((⟨0, by norm_num⟩ : Fin 3)) = 0 from rfl, hd0] at hi
    simp [a] at hi
  · rw [show ((⟨1, by norm_num⟩ : Fin 3)) = 1 from rfl, hd1] at hi
    simp [a] at hi
  · rw [show ((⟨2, by norm_num⟩ : Fin 3)) = 2 from rfl, hd2] at hi
    simp [a, h3] at hi
