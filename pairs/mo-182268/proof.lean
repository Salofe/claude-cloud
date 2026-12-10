import OMAStatements.S_mo_182268
import Mathlib

/-! The witness `w` of the usual problem corresponds to the witness `M + w` of the modified one.
The first coordinate forces any modified witness to have the form `M + w` with `1 ≤ w ≤ N`, and
then each remaining coordinate error equals `2 M` times the usual error `w a_i - Q n`. -/

open OMA.S_mo_182268

namespace OMA.Helpers

theorem fwd182268 (Q N K M T w e : ℤ) (hQ : 0 < Q) (hK : 0 < K) (hN : 0 ≤ N)
    (hM : M = (N + 1) * Q) (hT : T = 2 * K - 1) (hw1 : 1 ≤ w) (he : |e| < K) :
    |2 * M * e| < (M + w) * T := by
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have he' : |e| ≤ K - 1 := by omega
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * M)]
  have h1 : 2 * M * |e| ≤ 2 * M * (K - 1) := by
    exact mul_le_mul_of_nonneg_left he' (by positivity)
  have h2 : 0 < Q := hQ
  rw [hT]; nlinarith

theorem bwd182268 (Q N K M T w e : ℤ) (hQ : 0 < Q) (hK : 0 < K) (h2K : 2 * K ≤ Q)
    (hM : M = (N + 1) * Q) (hT : T = 2 * K - 1) (hwN : w ≤ N) (hw1 : 1 ≤ w)
    (he : |2 * M * e| < (M + w) * T) : |e| < K := by
  have hM0 : 0 ≤ M := by rw [hM]; nlinarith
  by_contra hc
  rw [not_lt] at hc
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * M)] at he
  have h1 : 2 * M * K ≤ 2 * M * |e| := mul_le_mul_of_nonneg_left hc (by positivity)
  rw [hT] at he
  have h3 : M < w * (2 * K - 1) := by nlinarith
  have h4 : w * (2 * K - 1) ≤ N * (2 * K - 1) := by
    apply mul_le_mul_of_nonneg_right hwN; omega
  have h5 : N * (2 * K - 1) < (N + 1) * Q := by nlinarith
  omega

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_182268.main := by
  intro d a Q N K hQ hN hK h2K M T
  have hM : M = (N + 1) * Q := rfl
  have hT : T = 2 * K - 1 := rfl
  clear_value M T
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hT1 : 1 ≤ T := by omega
  have hTQ : T < Q := by omega
  have hMN : N + 1 ≤ M := by rw [hM]; nlinarith
  unfold usual weak
  simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
  constructor
  · rintro ⟨w, hw1, hwN, h⟩
    refine ⟨M + w, by omega, by omega, ⟨1, ?_⟩, fun i => ?_⟩
    · have e : (M + w) * (2 * Q - T) - 2 * Q * M * 1 = 2 * Q * w - T * (M + w) := by ring
      rw [e, abs_lt]
      have hQw : Q * w ≤ Q * N := mul_le_mul_of_nonneg_left hwN hQ.le
      constructor
      · nlinarith
      · nlinarith
    · obtain ⟨n, hn⟩ := h i
      refine ⟨n + (N + 1) * a i, ?_⟩
      have e : (M + w) * (2 * M * a i) - 2 * Q * M * (n + (N + 1) * a i)
          = 2 * M * (w * a i - Q * n) := by rw [hM]; ring
      rw [e]
      exact OMA.Helpers.fwd182268 Q N K M T w _ hQ hK hN hM hT hw1 hn
  · rintro ⟨w', hw1, hwN, ⟨n, hn⟩, h⟩
    rw [abs_lt] at hn
    obtain ⟨hA, hB⟩ := hn
    have hu : 0 < w' - M * n := by nlinarith
    have hu2 : Q * (w' - M * n) < w' * T := by nlinarith
    have hn1 : 1 ≤ n := by
      by_contra hc
      rw [not_le] at hc
      have : M * n ≤ 0 := by nlinarith
      have h5 : w' * T ≤ (w' - M * n) * T := by nlinarith
      have h6 : (w' - M * n) * T < (w' - M * n) * Q := by nlinarith
      nlinarith
    have hn2 : n ≤ 1 := by
      by_contra hc
      rw [not_le] at hc
      have : 2 * M ≤ M * n := by nlinarith
      omega
    have hn' : n = 1 := le_antisymm hn2 hn1
    subst hn'
    refine ⟨w' - M, by omega, by omega, fun i => ?_⟩
    obtain ⟨m, hm⟩ := h i
    refine ⟨m - (N + 1) * a i, ?_⟩
    have e : w' * (2 * M * a i) - 2 * Q * M * m
        = 2 * M * ((w' - M) * a i - Q * (m - (N + 1) * a i)) := by rw [hM]; ring
    rw [e] at hm
    have hw : w' * T = (M + (w' - M)) * T := by ring
    rw [hw] at hm
    exact OMA.Helpers.bwd182268 Q N K M T (w' - M) _ hQ hK h2K hM hT (by omega) (by omega) hm
