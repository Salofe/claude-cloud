import OMAStatements.S_mo_132401
import Mathlib

namespace OMA.Helpers.Mo132401

theorem unit_phase (z : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ (c * z).im = 0 := by
  refine ⟨Complex.exp ((-(Complex.arg z) : ℝ) * Complex.I), Complex.norm_exp_ofReal_mul_I _, ?_⟩
  have h : Complex.exp ((-(Complex.arg z) : ℝ) * Complex.I) * z = (‖z‖ : ℂ) := by
    have hz := Complex.norm_mul_exp_arg_mul_I z
    calc Complex.exp ((-(Complex.arg z) : ℝ) * Complex.I) * z
        = Complex.exp ((-(Complex.arg z) : ℝ) * Complex.I) *
            ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) := by rw [hz]
      _ = (‖z‖ : ℂ) * Complex.exp ((-(Complex.arg z) : ℝ) * Complex.I +
            (Complex.arg z : ℂ) * Complex.I) := by rw [Complex.exp_add]; ring
      _ = (‖z‖ : ℂ) := by
            rw [show ((-(Complex.arg z) : ℝ) : ℂ) * Complex.I + (Complex.arg z : ℂ) * Complex.I = 0 by
              push_cast; ring, Complex.exp_zero, mul_one]
  rw [h]; simp

theorem pair_zero {a b : ℝ} (h : (a : ℂ) + (b : ℂ) * Complex.I = 0) : a = 0 ∧ b = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  exact ⟨h1, h2⟩

theorem sqrt_ne (s : ℝ) : Real.sqrt (1 + s ^ 2) ≠ 0 := by
  have : 0 < 1 + s ^ 2 := by positivity
  exact (Real.sqrt_pos.mpr this).ne'

theorem inv_sqrt_sq (s : ℝ) : (Real.sqrt (1 + s ^ 2))⁻¹ * (Real.sqrt (1 + s ^ 2))⁻¹ = (1 + s ^ 2)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by positivity)]

end OMA.Helpers.Mo132401

open Matrix in
open OMA.Helpers.Mo132401 OMA.S_mo_132401 in
theorem OMA.solution : type_of% @OMA.S_mo_132401.main := by
  intro L _ _ V _ _ ι q B r b u v ω hι hq hB hdet hω h6 h7 hnorm
  obtain ⟨hωω, huu, hvv, huv, huω, hvω⟩ := hnorm
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hω
  set G : Matrix (Fin r) (Fin r) ℤ := Matrix.of (fun i j => q (b i) (b j)) with hG
  -- B against ω in coordinates
  have hF : ∀ x : L, B (ι x) ω = ∑ j, c j * (q x (b j) : ℝ) := by
    intro x
    rw [← hc, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, hq]
  have hqsum : ∀ (a : Fin r → ℤ) (j : Fin r), q (∑ i, a i • b i) (b j) = (a ᵥ* G) j := by
    intro a j
    rw [map_sum, AddMonoidHom.finsetSum_apply]
    simp only [map_zsmul, AddMonoidHom.coe_smul, Pi.smul_apply, smul_eq_mul, Matrix.vecMul,
      dotProduct, hG, Matrix.of_apply]
  have hmemb : ∀ i, b i ∈ polarization b := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hsum_mem : ∀ a : Fin r → ℤ, (∑ i, a i • b i) ∈ polarization b := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmemb i)
  -- KEY: the coordinates of ω are ℚ-independent against integer vectors
  have key : ∀ n : Fin r → ℤ, ∑ j, c j * (n j : ℝ) = 0 → n = 0 := by
    intro n hn
    set a := n ᵥ* G.adjugate with ha
    have haG : a ᵥ* G = G.det • n := by
      rw [ha, Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul, Matrix.vecMul_one]
    have hm : ∀ j, q (∑ i, a i • b i) (b j) = G.det * n j := by
      intro j; rw [hqsum, haG]; simp
    have hB0 : B (ι (∑ i, a i • b i)) ω = 0 := by
      rw [hF]
      simp only [hm, Int.cast_mul]
      calc ∑ j, c j * ((G.det : ℝ) * (n j : ℝ)) = (G.det : ℝ) * ∑ j, c j * (n j : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = 0 := by rw [hn, mul_zero]
    have hm0 := h6 _ (hsum_mem a) hB0
    funext j
    have := hm j
    rw [hm0, map_zero, AddMonoidHom.zero_apply] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · exact absurd h hdet
    · simpa using h
  have part2 : ∀ x : L, B (ι x) ω = 0 ↔ ∀ m : L, m ∈ polarization b → q x m = 0 := by
    intro x
    constructor
    · intro h0
      have hn := key (fun j => q x (b j)) (by rw [← hF]; exact h0)
      intro m hm
      induction hm using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        exact congrFun hn i
      | zero => simp
      | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
      | smul k y _ hy => rw [map_zsmul, hy, smul_zero]
    · intro h0
      rw [hF]
      exact Finset.sum_eq_zero fun j _ => by rw [h0 _ (hmemb j)]; simp
  have hBvu : B v u = 0 := by rw [hB]; exact huv
  have hphase : ∀ (s : ℝ) (y : V), B y (phaseImag u v s) =
      (Real.sqrt (1 + s ^ 2))⁻¹ * (B y v + s * B y u) := by
    intro s y
    simp only [phaseImag, map_add, map_smul, smul_eq_mul]
  refine ⟨fun x => unit_phase _, part2, ?_, ?_, ?_⟩
  · intro η hη x hx
    obtain ⟨h1, h2⟩ := pair_zero hx
    by_contra hne
    exact hη x hne ((part2 x).mp h2) h1
  · intro s
    constructor
    · rw [hphase]
      simp only [phaseImag, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul]
      rw [hvv, hBvu, huv, huu]
      have hne : (1 + s ^ 2) ≠ 0 := by positivity
      set k := (Real.sqrt (1 + s ^ 2))⁻¹ with hk
      have e : k * (k * (B ω ω + s * 0) + s * (k * (0 + s * B ω ω))) =
          (k * k) * (1 + s ^ 2) * B ω ω := by ring
      rw [e, hk, inv_sqrt_sq, inv_mul_cancel₀ hne, one_mul]
    · rw [hB, hphase, hB ω v, hB ω u, hvω, huω]; ring
  · apply (Set.countable_range (fun x : L => -(B (ι x) v) / B (ι x) u)).mono
    rintro s ⟨x, hx0, hx⟩
    obtain ⟨h1, h2⟩ := pair_zero hx
    rw [hphase] at h1
    have h1' : B (ι x) v + s * B (ι x) u = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · exact absurd h (inv_ne_zero (sqrt_ne s))
      · exact h
    by_cases hu : B (ι x) u = 0
    · exfalso
      have hv : B (ι x) v = 0 := by rw [hu, mul_zero, add_zero] at h1'; exact h1'
      have hp : periodPair B (ι x) u v = 0 := by simp [periodPair, hu, hv]
      exact hx0 (h6 x ((h7 x).mpr hp) h2)
    · refine ⟨x, ?_⟩
      simp only
      field_simp
      linarith
