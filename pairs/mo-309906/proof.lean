import OMAStatements.S_mo_309906
import Mathlib

namespace OMA.Helpers

open OMA.S_mo_309906 Matrix

theorem m309_rod (a : Fin 3 → ℝ) (θ : ℝ) : rodrigues a θ =
    !![Real.cos θ + (1 - Real.cos θ) * (a 0 * a 0), (1 - Real.cos θ) * (a 0 * a 1) - Real.sin θ * a 2,
        (1 - Real.cos θ) * (a 0 * a 2) + Real.sin θ * a 1;
      (1 - Real.cos θ) * (a 1 * a 0) + Real.sin θ * a 2, Real.cos θ + (1 - Real.cos θ) * (a 1 * a 1),
        (1 - Real.cos θ) * (a 1 * a 2) - Real.sin θ * a 0;
      (1 - Real.cos θ) * (a 2 * a 0) - Real.sin θ * a 1, (1 - Real.cos θ) * (a 2 * a 1) + Real.sin θ * a 0,
        Real.cos θ + (1 - Real.cos θ) * (a 2 * a 2)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rodrigues, skew3, vecMulVec_apply] <;> ring

theorem m309_unit {a : Fin 3 → ℝ} (ha : dotProduct a a = 1) :
    a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = 1 := by
  simpa [dotProduct, Fin.sum_univ_three] using ha

theorem m309_SO (a : Fin 3 → ℝ) (ha : dotProduct a a = 1) (θ : ℝ) : IsSO (rodrigues a θ) := by
  have h := m309_unit ha
  have hcs := Real.cos_sq_add_sin_sq θ
  set c := Real.cos θ
  set s := Real.sin θ
  refine ⟨?_, ?_⟩
  · rw [mem_orthogonalGroup_iff, m309_rod]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three]
    · linear_combination (c - 1) * (a 0 ^ 2 * c - a 0 ^ 2 - c - 1) * h + (a 1 ^ 2 + a 2 ^ 2) * hcs
    · linear_combination (a 0 * a 1 * (c - 1) ^ 2) * h + (-(a 0 * a 1)) * hcs
    · linear_combination (a 0 * a 2 * (c - 1) ^ 2) * h + (-(a 0 * a 2)) * hcs
    · linear_combination (a 0 * a 1 * (c - 1) ^ 2) * h + (-(a 0 * a 1)) * hcs
    · linear_combination (a 1 ^ 2 * c ^ 2 - 2 * a 1 ^ 2 * c + a 1 ^ 2 + s ^ 2) * h +
        (-(a 1 - 1) * (a 1 + 1)) * hcs
    · linear_combination (a 1 * a 2 * (c - 1) ^ 2) * h + (-(a 1 * a 2)) * hcs
    · linear_combination (a 0 * a 2 * (c - 1) ^ 2) * h + (-(a 0 * a 2)) * hcs
    · linear_combination (a 1 * a 2 * (c - 1) ^ 2) * h + (-(a 1 * a 2)) * hcs
    · linear_combination (a 2 ^ 2 * c ^ 2 - 2 * a 2 ^ 2 * c + a 2 ^ 2 + s ^ 2) * h +
        (-(a 2 - 1) * (a 2 + 1)) * hcs
  · rw [m309_rod, det_fin_three]
    simp
    linear_combination (-(a 0) ^ 2 * c * s ^ 2 + a 0 ^ 2 * s ^ 2 - a 1 ^ 2 * c * s ^ 2 +
      a 1 ^ 2 * s ^ 2 - a 2 ^ 2 * c * s ^ 2 + a 2 ^ 2 * s ^ 2 - c ^ 3 + c ^ 2 + s ^ 2) * h + hcs

/-- From `a × b = 0` and unit lengths, `b = ± a`. -/
theorem m309_pm {a b : Fin 3 → ℝ} (ha : dotProduct a a = 1) (hb : dotProduct b b = 1)
    (c0 : a 1 * b 2 - a 2 * b 1 = 0) (c1 : a 2 * b 0 - a 0 * b 2 = 0)
    (c2 : a 0 * b 1 - a 1 * b 0 = 0) : b = a ∨ b = -a := by
  have h1 := m309_unit ha
  have h2 := m309_unit hb
  set t := a 0 * b 0 + a 1 * b 1 + a 2 * b 2
  have ht : t ^ 2 = 1 := by
    have : (a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 +
        (a 0 * b 1 - a 1 * b 0) ^ 2 + t ^ 2 =
        (a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) := by ring
    rw [c0, c1, c2, h1, h2] at this
    linarith
  have hsum : (b 0 - t * a 0) ^ 2 + (b 1 - t * a 1) ^ 2 + (b 2 - t * a 2) ^ 2 = 0 := by
    have : (b 0 - t * a 0) ^ 2 + (b 1 - t * a 1) ^ 2 + (b 2 - t * a 2) ^ 2 =
        (b 0 * b 0 + b 1 * b 1 + b 2 * b 2) - 2 * t * t +
          t ^ 2 * (a 0 * a 0 + a 1 * a 1 + a 2 * a 2) := by ring
    rw [this, h1, h2]; nlinarith
  clear_value t
  have q0 := sq_nonneg (b 0 - t * a 0)
  have q1 := sq_nonneg (b 1 - t * a 1)
  have q2 := sq_nonneg (b 2 - t * a 2)
  have z0 : (b 0 - t * a 0) ^ 2 = 0 := le_antisymm (by linarith) q0
  have z1 : (b 1 - t * a 1) ^ 2 = 0 := le_antisymm (by linarith) q1
  have z2 : (b 2 - t * a 2) ^ 2 = 0 := le_antisymm (by linarith) q2
  have e0 : b 0 = t * a 0 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp z0; linarith
  have e1 : b 1 = t * a 1 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp z1; linarith
  have e2 : b 2 = t * a 2 := by have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp z2; linarith
  have ht' : t = 1 ∨ t = -1 := by
    have : (t - 1) * (t + 1) = 0 := by linear_combination ht
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  rcases ht' with h | h
  · left
    funext i
    fin_cases i
    · show b 0 = a 0; rw [e0, h, one_mul]
    · show b 1 = a 1; rw [e1, h, one_mul]
    · show b 2 = a 2; rw [e2, h, one_mul]
  · right
    funext i
    fin_cases i
    · show b 0 = (-a) 0; rw [Pi.neg_apply, e0, h]; ring
    · show b 1 = (-a) 1; rw [Pi.neg_apply, e1, h]; ring
    · show b 2 = (-a) 2; rw [Pi.neg_apply, e2, h]; ring

theorem m309_neg_rod (a : Fin 3 → ℝ) (β : ℝ) : rodrigues (-a) β = rodrigues a (-β) := by
  rw [m309_rod, m309_rod]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Real.cos_neg, Real.sin_neg] <;> ring

theorem m309_same_comm (a : Fin 3 → ℝ) (α β : ℝ) :
    rodrigues a α * rodrigues a β = rodrigues a β * rodrigues a α := by
  rw [m309_rod, m309_rod, mul_fin_three, mul_fin_three]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem m309_comm_of_pm {a b : Fin 3 → ℝ} (h : b = a ∨ b = -a) (α β : ℝ) :
    rodrigues a α * rodrigues b β = rodrigues b β * rodrigues a α := by
  rcases h with rfl | rfl
  · exact m309_same_comm b α β
  · rw [m309_neg_rod]; exact m309_same_comm a α (-β)

theorem m309_pm_of_comm {a b : Fin 3 → ℝ} (ha : dotProduct a a = 1) (hb : dotProduct b b = 1)
    (h : ∀ α β : ℝ, rodrigues a α * rodrigues b β = rodrigues b β * rodrigues a α) :
    b = a ∨ b = -a := by
  have hab := h (Real.pi / 2) (Real.pi / 2)
  rw [m309_rod, m309_rod, mul_fin_three, mul_fin_three] at hab
  simp only [Real.cos_pi_div_two, Real.sin_pi_div_two] at hab
  have g : ∀ i j, (!![(0:ℝ), 0, 0; 0, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) i j = 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> rfl
  have E := fun i j => congrFun (congrFun hab i) j
  have e00 := E 0 0; have e01 := E 0 1; have e02 := E 0 2
  have e10 := E 1 0; have e11 := E 1 1; have e12 := E 1 2
  have e20 := E 2 0; have e21 := E 2 1; have e22 := E 2 2
  simp at e00 e01 e02 e10 e11 e12 e20 e21 e22
  have h1 := m309_unit ha
  have h2 := m309_unit hb
  apply m309_pm ha hb
  · linear_combination (a 0 / 2) * e00 + (a 1 / 4) * e01 + (a 2 / 4) * e02 + (a 1 / 4) * e10 +
      (-1 / 4) * e12 + (a 2 / 4) * e20 + (1 / 4) * e21 + (-(a 1 * b 2 - a 2 * b 1) / 2) * h1
  · linear_combination (a 0 / 4) * e01 + (1 / 4) * e02 + (a 0 / 4) * e10 + (a 1 / 2) * e11 +
      (a 2 / 4) * e12 + (-1 / 4) * e20 + (a 2 / 4) * e21 + ((a 0 * b 2 - a 2 * b 0) / 2) * h1
  · linear_combination (-(a 2) / 2) * e00 + (-1 / 4) * e01 + (a 0 / 4) * e02 + (1 / 4) * e10 +
      (-(a 2) / 2) * e11 + (a 1 / 4) * e12 + (a 0 / 4) * e20 + (a 1 / 4) * e21 +
      (-(a 0 * b 1 - a 1 * b 0) / 2) * h1

end OMA.Helpers

namespace OMA.Helpers

open OMA.S_mo_309906 Matrix

theorem m309_rod_mulVec_self {a : Fin 3 → ℝ} (ha : dotProduct a a = 1) (θ : ℝ) :
    rodrigues a θ *ᵥ a = a := by
  have h := m309_unit ha
  rw [m309_rod]
  funext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]
  · linear_combination ((1 - Real.cos θ) * a 0) * h
  · linear_combination ((1 - Real.cos θ) * a 1) * h
  · linear_combination ((1 - Real.cos θ) * a 2) * h

theorem m309_eig_of_pm {a b : Fin 3 → ℝ} (ha : dotProduct a a = 1) (h : b = a ∨ b = -a) :
    ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ ∀ α β : ℝ, ∃ lam : ℝ,
      (rodrigues a α + rodrigues b β) *ᵥ v = lam • v := by
  refine ⟨a, fun h0 => by simp [h0] at ha, fun α β => ⟨2, ?_⟩⟩
  have hb : rodrigues b β *ᵥ a = a := by
    rcases h with rfl | rfl
    · exact m309_rod_mulVec_self ha β
    · rw [m309_neg_rod]; exact m309_rod_mulVec_self ha (-β)
  rw [add_mulVec, m309_rod_mulVec_self ha, hb, two_smul]

theorem m309_rod_zero (a : Fin 3 → ℝ) : rodrigues a 0 = 1 := by
  simp [rodrigues]

/-- From the two half-turn/quarter-turn eigen conditions, `a` is parallel to `v`. -/
theorem m309_par {a v : Fin 3 → ℝ} (ha : dotProduct a a = 1) (hv : v ≠ 0)
    (hS1 : ∃ lam : ℝ, (rodrigues a (Real.pi / 2) + 1) *ᵥ v = lam • v)
    (hS3 : ∃ lam : ℝ, (rodrigues a Real.pi + 1) *ᵥ v = lam • v) :
    (a 0 * v 0 + a 1 * v 1 + a 2 * v 2) ≠ 0 ∧ ∃ μ : ℝ, ∀ i,
      2 * a i * (a 0 * v 0 + a 1 * v 1 + a 2 * v 2) = μ * v i := by
  have h := m309_unit ha
  obtain ⟨l1, h1⟩ := hS1
  obtain ⟨l3, h3⟩ := hS3
  rw [m309_rod, Real.cos_pi_div_two, Real.sin_pi_div_two] at h1
  rw [m309_rod, Real.cos_pi, Real.sin_pi] at h3
  have k := fun i => congrFun h1 i
  have m := fun i => congrFun h3 i
  have k0 := k 0; have k1 := k 1; have k2 := k 2
  have m0 := m 0; have m1 := m 1; have m2 := m 2
  simp [mulVec, dotProduct, Fin.sum_univ_three, Matrix.one_apply] at k0 k1 k2 m0 m1 m2
  set D := a 0 * v 0 + a 1 * v 1 + a 2 * v 2 with hD
  have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    by_contra hneg
    have q0 := sq_nonneg (v 0); have q1 := sq_nonneg (v 1); have q2 := sq_nonneg (v 2)
    have z0 : v 0 ^ 2 = 0 := by linarith
    have z1 : v 1 ^ 2 = 0 := by linarith
    have z2 : v 2 ^ 2 = 0 := by linarith
    apply hv
    funext i
    fin_cases i
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp z0
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp z1
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp z2
  have hD0 : D ≠ 0 := by
    intro hD0
    have hl : (l1 - 1) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) = 0 := by
      linear_combination (-(v 0)) * k0 + (-(v 1)) * k1 + (-(v 2)) * k2 + D * hD0
    have hl1 : l1 = 1 := by
      rcases mul_eq_zero.mp hl with h' | h'
      · linarith
      · linarith
    have x0 : a 1 * v 2 - a 2 * v 1 = 0 := by linear_combination k0 - a 0 * hD0 + (v 0) * hl1
    have x1 : a 2 * v 0 - a 0 * v 2 = 0 := by linear_combination k1 - a 1 * hD0 + (v 1) * hl1
    have x2 : a 0 * v 1 - a 1 * v 0 = 0 := by linear_combination k2 - a 2 * hD0 + (v 2) * hl1
    have lag : (a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) =
        D ^ 2 + (a 1 * v 2 - a 2 * v 1) ^ 2 + (a 2 * v 0 - a 0 * v 2) ^ 2 +
          (a 0 * v 1 - a 1 * v 0) ^ 2 := by rw [hD]; ring
    rw [h, hD0, x0, x1, x2] at lag
    linarith
  refine ⟨hD0, l3, fun i => ?_⟩
  fin_cases i
  · show 2 * a 0 * D = l3 * v 0
    linear_combination m0
  · show 2 * a 1 * D = l3 * v 1
    linear_combination m1
  · show 2 * a 2 * D = l3 * v 2
    linear_combination m2

theorem m309_pm_of_eig {a b : Fin 3 → ℝ} (ha : dotProduct a a = 1) (hb : dotProduct b b = 1)
    (h : ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ ∀ α β : ℝ, ∃ lam : ℝ,
      (rodrigues a α + rodrigues b β) *ᵥ v = lam • v) : b = a ∨ b = -a := by
  obtain ⟨v, hv, hall⟩ := h
  have pa := m309_par ha hv (by simpa [m309_rod_zero] using hall (Real.pi / 2) 0)
    (by simpa [m309_rod_zero] using hall Real.pi 0)
  have pb := m309_par hb hv (by simpa [m309_rod_zero, add_comm] using hall 0 (Real.pi / 2))
    (by simpa [m309_rod_zero, add_comm] using hall 0 Real.pi)
  obtain ⟨hD, μ, hμ⟩ := pa
  obtain ⟨hE, ν, hν⟩ := pb
  set D := a 0 * v 0 + a 1 * v 1 + a 2 * v 2
  set E := b 0 * v 0 + b 1 * v 1 + b 2 * v 2
  have hDE : 4 * D * E ≠ 0 := by positivity
  have a0 := hμ 0; have a1 := hμ 1; have a2 := hμ 2
  have b0 := hν 0; have b1 := hν 1; have b2 := hν 2
  apply m309_pm ha hb
  · have : 4 * D * E * (a 1 * b 2 - a 2 * b 1) = 0 := by
      linear_combination (2 * b 2 * E) * a1 + (μ * v 1) * b2 - (2 * b 1 * E) * a2 - (μ * v 2) * b1
    simpa [hDE] using this
  · have : 4 * D * E * (a 2 * b 0 - a 0 * b 2) = 0 := by
      linear_combination (2 * b 0 * E) * a2 + (μ * v 2) * b0 - (2 * b 2 * E) * a0 - (μ * v 0) * b2
    simpa [hDE] using this
  · have : 4 * D * E * (a 0 * b 1 - a 1 * b 0) = 0 := by
      linear_combination (2 * b 1 * E) * a0 + (μ * v 0) * b1 - (2 * b 0 * E) * a1 - (μ * v 1) * b0
    simpa [hDE] using this

end OMA.Helpers

namespace OMA.Helpers

open OMA.S_mo_309906 Matrix

variable {n : ℕ}

/-- Projection onto the plane spanned by coordinates `i, j`. -/
def m309P (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ := single i i 1 + single j j 1

/-- Quarter-turn generator in the plane `i, j`. -/
def m309J (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ := single j i 1 - single i j 1

/-- Rotation by `θ` in the coordinate plane `i, j`. -/
noncomputable def m309G (i j : Fin n) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + (Real.cos θ - 1) • m309P i j + Real.sin θ • m309J i j

theorem m309_ss {a b c d : Fin n} (h : b ≠ c) (x y : ℝ) :
    single a b x * single c d y = (0 : Matrix (Fin n) (Fin n) ℝ) :=
  single_mul_single_of_ne x a b c h y

theorem m309_PP {i j : Fin n} (h : i ≠ j) : m309P i j * m309P i j = m309P i j := by
  simp [m309P, add_mul, mul_add, m309_ss h,
    m309_ss h.symm]

theorem m309_PJ {i j : Fin n} (h : i ≠ j) : m309P i j * m309J i j = m309J i j := by
  simp [m309P, m309J, add_mul, mul_add, mul_sub, m309_ss h,
    m309_ss h.symm]
  try abel

theorem m309_JP {i j : Fin n} (h : i ≠ j) : m309J i j * m309P i j = m309J i j := by
  simp [m309P, m309J, sub_mul, mul_add, m309_ss h,
    m309_ss h.symm]
  try abel

theorem m309_JJ {i j : Fin n} (h : i ≠ j) : m309J i j * m309J i j = -m309P i j := by
  simp [m309P, m309J, sub_mul, mul_sub, m309_ss h,
    m309_ss h.symm]
  try abel

theorem m309G_mul {i j : Fin n} (h : i ≠ j) (α β : ℝ) :
    m309G i j α * m309G i j β = m309G i j (α + β) := by
  simp only [m309G, add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, m309_PP h, m309_PJ h, m309_JP h, m309_JJ h, Real.cos_add, Real.sin_add]
  module

theorem m309G_zero (i j : Fin n) : m309G i j 0 = 1 := by
  simp [m309G]

theorem m309G_transpose {i j : Fin n} (θ : ℝ) : (m309G i j θ).transpose = m309G i j (-θ) := by
  have hP : (m309P i j).transpose = m309P i j := by
    simp [m309P, transpose_add, transpose_single]
  have hJ : (m309J i j).transpose = -m309J i j := by
    simp [m309J, transpose_sub, transpose_single]
  simp only [m309G, transpose_add, transpose_smul, transpose_one, hP, hJ, Real.cos_neg,
    Real.sin_neg, smul_neg, neg_smul]

theorem m309G_SO {i j : Fin n} (h : i ≠ j) (θ : ℝ) : IsSO (m309G i j θ) := by
  have horth : ∀ t, m309G i j t * (m309G i j t).transpose = 1 := by
    intro t
    rw [m309G_transpose, m309G_mul h, add_neg_cancel, m309G_zero]
  refine ⟨?_, ?_⟩
  · rw [mem_orthogonalGroup_iff]
    simpa [star_eq_conjTranspose] using horth θ
  · have e : m309G i j θ = m309G i j (θ / 2) * m309G i j (θ / 2) := by
      rw [m309G_mul h]; ring_nf
    rw [e, det_mul]
    have := congrArg det (horth (θ / 2))
    rw [det_mul, det_transpose, det_one] at this
    exact this

theorem m309_mulVec_fix {i j k : Fin n} (hik : i ≠ k) (hjk : j ≠ k) (θ : ℝ) :
    m309G i j θ *ᵥ Pi.single k 1 = Pi.single k 1 := by
  funext x
  simp [m309G, m309P, m309J, add_mulVec, sub_mulVec, single_mulVec, Function.update_apply,
    Pi.single_apply, hik, hjk, -mulVec_single, smul_mulVec]
  try (split_ifs <;> simp_all)

theorem m309_part2 (n : ℕ) (hn : 4 ≤ n) :
    ∃ (A B : ℝ → Matrix (Fin n) (Fin n) ℝ),
      (∀ θ, IsSO (A θ) ∧ IsSO (B θ)) ∧
      (A 0 = 1 ∧ ∀ α α', A (α + α') = A α * A α') ∧
      (B 0 = 1 ∧ ∀ β β', B (β + β') = B β * B β') ∧
      (∃ α β, A α * B β ≠ B β * A α) ∧
      (∃ v : Fin n → ℝ, v ≠ 0 ∧ ∀ α β : ℝ, ∃ lam : ℝ, (A α + B β) *ᵥ v = lam • v) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have h03 : i0 ≠ i3 := by simp [i0, i3, Fin.ext_iff]
  have h13 : i1 ≠ i3 := by simp [i1, i3, Fin.ext_iff]
  have h23 : i2 ≠ i3 := by simp [i2, i3, Fin.ext_iff]
  refine ⟨m309G i0 i1, m309G i0 i2, fun θ => ⟨m309G_SO h01 θ, m309G_SO h02 θ⟩,
    ⟨m309G_zero _ _, fun α α' => (m309G_mul h01 α α').symm⟩,
    ⟨m309G_zero _ _, fun β β' => (m309G_mul h02 β β').symm⟩, ⟨Real.pi / 2, Real.pi / 2, ?_⟩,
    ⟨Pi.single i3 1, by simp, fun α β => ⟨2, ?_⟩⟩⟩
  · intro hc
    have := congrFun (congrFun hc i0) i2
    simp [m309G, m309P, m309J, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, single_apply, h01, h02, h12, h01.symm, h02.symm, h12.symm,
      Real.cos_pi_div_two, Real.sin_pi_div_two] at this
  · rw [add_mulVec, m309_mulVec_fix h03 h13, m309_mulVec_fix h03 h23, two_smul]

end OMA.Helpers

open OMA.Helpers OMA.S_mo_309906 in
theorem OMA.solution : type_of% @OMA.S_mo_309906.main := by
  refine ⟨fun a b ha hb => ⟨fun θ => m309_SO a ha θ, ?_, ?_⟩, fun n hn => m309_part2 n hn⟩
  · constructor
    · intro h
      exact fun α β => m309_comm_of_pm (m309_pm_of_eig ha hb h) α β
    · intro h
      exact m309_eig_of_pm ha (m309_pm_of_comm ha hb h)
  · exact ⟨m309_pm_of_comm ha hb, fun h => m309_comm_of_pm h⟩
