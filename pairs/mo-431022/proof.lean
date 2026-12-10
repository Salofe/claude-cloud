import OMAStatements.S_mo_431022
import Mathlib

open Matrix
open scoped ComplexOrder

namespace OMA.Helpers

theorem mo431022_real (t : ℝ) (ht : 0 ≤ t) (m : ℕ) (hm : 1 ≤ m) (h : t ^ (2 * m) = t ^ m) :
    t * t = t := by
  rw [pow_mul', sq] at h
  have h2 : t ^ m * (t ^ m - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · have : t = 0 := pow_eq_zero_iff (by omega) |>.mp h3
    rw [this, mul_zero]
  · have : t ^ m = 1 := by linarith
    have : t = 1 := (pow_eq_one_iff_of_nonneg ht (by omega)).mp this
    rw [this, mul_one]

theorem mo431022_idem (n : ℕ) (a : Matrix (Fin n) (Fin n) ℂ) (ha : a.PosSemidef) (m : ℕ)
    (hm : 1 ≤ m) (h : a ^ (2 * m) = a ^ m) : a * a = a := by
  have hA := ha.1.spectral_theorem
  set φ := Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ) ha.1.eigenvectorUnitary with hφ
  set D : Matrix (Fin n) (Fin n) ℂ := diagonal ((RCLike.ofReal : ℝ → ℂ) ∘ ha.1.eigenvalues) with hDdef
  have hD : D ^ (2 * m) = D ^ m := by
    have e : φ (D ^ (2 * m)) = φ (D ^ m) := by
      rw [map_pow, map_pow, ← hA]
      exact h
    exact φ.injective e
  have hD2 : D * D = D := by
    rw [hDdef, diagonal_mul_diagonal]
    congr 1
    funext i
    have e := congrFun (congrFun hD i) i
    rw [hDdef, diagonal_pow, diagonal_pow, diagonal_apply_eq, diagonal_apply_eq] at e
    simp only [Pi.pow_apply, Function.comp_apply] at e ⊢
    have e2 : (ha.1.eigenvalues i) ^ (2 * m) = (ha.1.eigenvalues i) ^ m := by exact_mod_cast e
    have := mo431022_real _ (ha.eigenvalues_nonneg i) m hm e2
    exact_mod_cast this
  calc a * a = φ (D * D) := by rw [map_mul, ← hA]
    _ = a := by rw [hD2, ← hA]

theorem mo431022_zero (n : ℕ) (r : Matrix (Fin n) (Fin n) ℂ) (h : r * r.conjTranspose = 0) :
    r = 0 := self_mul_conjTranspose_eq_zero.mp h

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_431022.main := by
  intro n S hmul hstar hpow
  have proj : ∀ x ∈ S, x * x.conjTranspose * (x * x.conjTranspose) = x * x.conjTranspose := by
    intro x hx
    obtain ⟨m, hm, h⟩ := hpow _ (hmul _ hx _ (hstar _ hx))
    exact mo431022_idem n _ (posSemidef_self_mul_conjTranspose x) m hm h
  intro x hx y hy
  constructor
  · have hp := proj x hx
    apply sub_eq_zero.mp
    apply mo431022_zero
    have e : (x * x.conjTranspose * x - x) * (x * x.conjTranspose * x - x).conjTranspose =
        x * x.conjTranspose * (x * x.conjTranspose) * (x * x.conjTranspose) -
          x * x.conjTranspose * (x * x.conjTranspose) - x * x.conjTranspose * (x * x.conjTranspose) +
          x * x.conjTranspose := by
      simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose]
      noncomm_ring
    rw [e, hp, hp]
    abel
  · set p := x * x.conjTranspose with hpdef
    set q := y * y.conjTranspose with hqdef
    have hpS : p ∈ S := hmul _ hx _ (hstar _ hx)
    have hqS : q ∈ S := hmul _ hy _ (hstar _ hy)
    have pp : p * p = p := proj x hx
    have qq : q * q = q := proj y hy
    have ph : p.conjTranspose = p := by
      rw [hpdef, conjTranspose_mul, conjTranspose_conjTranspose]
    have qh : q.conjTranspose = q := by
      rw [hqdef, conjTranspose_mul, conjTranspose_conjTranspose]
    clear_value p q
    have pqS : p * q ∈ S := hmul _ hpS _ hqS
    have e1 : (p * q) * (p * q).conjTranspose = p * q * p := by
      rw [conjTranspose_mul, ph, qh, ← mul_assoc, mul_assoc p q q, qq]
    have pqp : p * q * p * (p * q * p) = p * q * p := by
      have := proj (p * q) pqS
      rw [e1] at this
      exact this
    have pp' : ∀ X : Matrix (Fin n) (Fin n) ℂ, p * (p * X) = p * X := by
      intro X; rw [← mul_assoc, pp]
    have qq' : ∀ X : Matrix (Fin n) (Fin n) ℂ, q * (q * X) = q * X := by
      intro X; rw [← mul_assoc, qq]
    have pqp' : p * (q * (p * (q * p))) = p * (q * p) := by
      simpa only [mul_assoc, pp'] using pqp
    have r0 : (1 - p) * q * p = 0 := by
      apply conjTranspose_mul_self_eq_zero.mp
      have e : ((1 - p) * q * p).conjTranspose * ((1 - p) * q * p) =
          p * (q * q * p) - p * (q * p * (q * p)) - p * (q * p * (q * p)) +
            p * (q * p * (p * (q * p))) := by
        simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, ph, qh]
        noncomm_ring
      rw [e]
      simp only [mul_assoc, pp', qq', pp, qq, pqp']
      abel
    have r1 : q * p = p * q * p := by
      have e : (1 - p) * q * p = q * p - p * q * p := by noncomm_ring
      rw [e] at r0
      exact sub_eq_zero.mp r0
    calc p * q = (q * p).conjTranspose := by rw [conjTranspose_mul, ph, qh]
      _ = (p * q * p).conjTranspose := by rw [r1]
      _ = p * q * p := by rw [conjTranspose_mul, conjTranspose_mul, ph, qh, mul_assoc]
      _ = q * p := r1.symm
