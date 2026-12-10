import OMAStatements.S_mo_492780
import Mathlib

/-!
Proof idea. Write `a, b, c` for the generators. A general lemma: if `x y w = 1`, `x w x = w x w`
and `y w y = w y w` then `x y⁻¹ x = y⁻²`, `y x⁻¹ y = x⁻²` and `x³ = y⁻³`. Applied to the cyclic
rotations `(a,b,c)`, `(b,c,a)`, `(c,a,b)` this gives `a³ = c³ = a⁻³`, so `a⁶ = 1`, `b³ = a³`,
`b b a = a⁵ b` and `b a a = a⁴ b b`. Hence the 24 words `a^i t_j` (`i < 6`,
`t = 1, b, b b, b a`) are closed under right multiplication by the generators and their inverses
and cover the group. A homomorphism to `SL(2, ZMod 3)` separates these 24 words (checked by
`decide`), so the group has exactly 24 elements and this homomorphism is injective; the given
word maps to `1`.
-/

namespace OMA.Helpers

open OMA.S_mo_492780

theorem tw_cubes {H : Type*} [Group H] (x y w : H) (hw : x * y * w = 1)
    (h1 : x * w * x = w * x * w) (h2 : y * w * y = w * y * w) :
    x * y⁻¹ * x = y⁻¹ * y⁻¹ ∧ y * x⁻¹ * y = x⁻¹ * x⁻¹ ∧ x ^ 3 = (y ^ 3)⁻¹ := by
  have hw' : w = y⁻¹ * x⁻¹ := by
    have : w = (x * y)⁻¹ * (x * y * w) := by group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [this, hw]; group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  subst hw'
  have e1 : x * y⁻¹ * x = y⁻¹ * y⁻¹ := by
    have h := congrArg (fun z => z * (y⁻¹ * x⁻¹ * x * (y⁻¹ * x⁻¹))⁻¹) h1
    simp only [mul_inv_cancel] at h
    have k : x * (y⁻¹ * x⁻¹) * x * (y⁻¹ * x⁻¹ * x * (y⁻¹ * x⁻¹))⁻¹ =
        (x * y⁻¹ * x) * (y⁻¹ * y⁻¹)⁻¹ := by group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [k] at h
    exact mul_inv_eq_one.mp h
  have e2 : y * x⁻¹ * y = x⁻¹ * x⁻¹ := by
    have h := congrArg (fun z => z * (y⁻¹ * x⁻¹ * y * (y⁻¹ * x⁻¹))⁻¹) h2
    simp only [mul_inv_cancel] at h
    have k : y * (y⁻¹ * x⁻¹) * y * (y⁻¹ * x⁻¹ * y * (y⁻¹ * x⁻¹))⁻¹ =
        y⁻¹ * ((y * x⁻¹ * y) * (x⁻¹ * x⁻¹)⁻¹) * y := by group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [k] at h
    have hz : (y * x⁻¹ * y) * (x⁻¹ * x⁻¹)⁻¹ = 1 := by
      have e : (y * x⁻¹ * y) * (x⁻¹ * x⁻¹)⁻¹ =
          y * (y⁻¹ * ((y * x⁻¹ * y) * (x⁻¹ * x⁻¹)⁻¹) * y) * y⁻¹ := by group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [e, h]; group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    exact mul_inv_eq_one.mp hz
  refine ⟨e1, e2, ?_⟩
  have k1 : x ^ 3 = x * (y * x⁻¹ * y)⁻¹ := by
    rw [e2]; group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have k2 : x * (y * x⁻¹ * y)⁻¹ = (x * y⁻¹ * x) * y⁻¹ := by group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [k1, k2, e1]; group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]

theorem tw_core {H : Type*} [Group H] (a b c : H) (hp : a * b * c = 1)
    (hab : a * b * a = b * a * b) (hac : a * c * a = c * a * c) (hbc : b * c * b = c * b * c) :
    a ^ 6 = 1 ∧ b ^ 6 = 1 ∧ b * b * b = a ^ 3 ∧ b * b * a = a ^ 5 * b ∧
      b * a * a = a ^ 4 * (b * b) ∧ c = b ^ 5 * a ^ 5 ∧ c⁻¹ = a * b ∧ a⁻¹ = a ^ 5 ∧
      b⁻¹ = b ^ 5 := by
  have hc : c = b⁻¹ * a⁻¹ := by
    have : c = (a * b)⁻¹ * (a * b * c) := by group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [this, hp]; group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have hp2 : b * c * a = 1 := by
    have : b * c * a = a⁻¹ * (a * b * c) * a := by group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [this, hp]; group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have hp3 : c * a * b = 1 := by
    have : c * a * b = (a * b)⁻¹ * (a * b * c) * (a * b) := by group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [this, hp]; group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  obtain ⟨e1, e2, h1⟩ := tw_cubes a b c hp hac hbc
  have h2 := (tw_cubes b c a hp2 hab.symm (hac.symm)).2.2
  have h3 := (tw_cubes c a b hp3 hbc.symm hab).2.2
  have hsq : a ^ 3 = (a ^ 3)⁻¹ := by
    calc a ^ 3 = (b ^ 3)⁻¹ := h1
      _ = c ^ 3 := by rw [h2, inv_inv]
      _ = (a ^ 3)⁻¹ := h3
  have h6 : a ^ 6 = 1 := by
    calc a ^ 6 = a ^ 3 * a ^ 3 := by group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = a ^ 3 * (a ^ 3)⁻¹ := by rw [← hsq]
      _ = 1 := mul_inv_cancel _
  have hb3 : b ^ 3 = a ^ 3 := by
    have : b ^ 3 = (a ^ 3)⁻¹ := by rw [h1, inv_inv]
    rw [this, ← hsq]
  have hb6 : b ^ 6 = 1 := by
    calc b ^ 6 = b ^ 3 * b ^ 3 := by group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = a ^ 3 * a ^ 3 := by rw [hb3]
      _ = a ^ 6 := by group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = 1 := h6
  have ka : a⁻¹ = a ^ 5 := by
    calc a⁻¹ = a⁻¹ * a ^ 6 := by rw [h6]; group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = a ^ 5 := by group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have kb : b⁻¹ = b ^ 5 := by
    calc b⁻¹ = b⁻¹ * b ^ 6 := by rw [hb6]; group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = b ^ 5 := by group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  refine ⟨h6, hb6, ?_, ?_, ?_, ?_, ?_, ka, kb⟩
  · calc b * b * b = b ^ 3 := by rw [pow_three, mul_assoc]
      _ = a ^ 3 := hb3
  · calc b * b * a = (a * b⁻¹ * a)⁻¹ * a := by rw [e1, mul_inv_rev, inv_inv]
      _ = a⁻¹ * b := by group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = a ^ 5 * b := by rw [ka]
  · calc b * a * a = b * (b * a⁻¹ * b)⁻¹ := by rw [e2, mul_inv_rev, inv_inv, mul_assoc]
      _ = a * b⁻¹ := by group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = a * b ^ 6 * b⁻¹ := by rw [hb6]; group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = a * b ^ 3 * (b * b) := by group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = a * a ^ 3 * (b * b) := by rw [hb3]
      _ = a ^ 4 * (b * b) := by group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  · rw [hc, ka, kb]
  · rw [hc]; group <;> simp only [pow_succ, pow_zero, one_mul, mul_assoc]

abbrev ga : G := PresentedGroup.of 0
abbrev gb : G := PresentedGroup.of 1
abbrev gc : G := PresentedGroup.of 2

theorem tw_braid (i j : Fin 3) :
    (PresentedGroup.of i : G) * PresentedGroup.of j * PresentedGroup.of i =
      PresentedGroup.of j * PresentedGroup.of i * PresentedGroup.of j := by
  have h : PresentedGroup.mk relations (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (Or.inl ⟨i, j, rfl⟩)
  simp only [map_mul, map_inv] at h
  exact mul_inv_eq_one.mp h

theorem tw_prod : ga * gb * gc = 1 := by
  have h : PresentedGroup.mk relations (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2) = 1 :=
    PresentedGroup.one_of_mem (Or.inr rfl)
  rw [map_mul, map_mul] at h
  exact h

theorem tw_all : ga ^ 6 = 1 ∧ gb ^ 6 = 1 ∧ gb * gb * gb = ga ^ 3 ∧ gb * gb * ga = ga ^ 5 * gb ∧
      gb * ga * ga = ga ^ 4 * (gb * gb) ∧ gc = gb ^ 5 * ga ^ 5 ∧ gc⁻¹ = ga * gb ∧ ga⁻¹ = ga ^ 5 ∧
      gb⁻¹ = gb ^ 5 :=
  tw_core ga gb gc tw_prod (tw_braid 0 1) (tw_braid 0 2) (tw_braid 1 2)

theorem tw_a6 : ga ^ 6 = 1 := tw_all.1
theorem tw_bbb : gb * gb * gb = ga ^ 3 := tw_all.2.2.1
theorem tw_bba : gb * gb * ga = ga ^ 5 * gb := tw_all.2.2.2.1
theorem tw_baa : gb * ga * ga = ga ^ 4 * (gb * gb) := tw_all.2.2.2.2.1
theorem tw_c_eq : gc = gb ^ 5 * ga ^ 5 := tw_all.2.2.2.2.2.1
theorem tw_cinv : gc⁻¹ = ga * gb := tw_all.2.2.2.2.2.2.1
theorem tw_ainv : ga⁻¹ = ga ^ 5 := tw_all.2.2.2.2.2.2.2.1
theorem tw_binv : gb⁻¹ = gb ^ 5 := tw_all.2.2.2.2.2.2.2.2

theorem tw_pow_mod (n : ℕ) : ga ^ (n % 6) = ga ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul, tw_a6, one_pow, one_mul]

theorem tw_bab : gb * ga * gb = ga * (gb * ga) := by
  rw [← mul_assoc]; exact (tw_braid 1 0)

/-- The transversal. -/
def twT : Fin 4 → G := ![1, gb, gb * gb, gb * ga]

def twCover (g : G) : Prop := ∃ (i : ℕ) (j : Fin 4), g = ga ^ i * twT j

theorem twCover_mul_a (g : G) (hg : twCover g) : twCover (g * ga) := by
  obtain ⟨i, j, rfl⟩ := hg
  fin_cases j
  · exact ⟨i + 1, 0, by simp [twT, pow_succ]⟩
  · exact ⟨i, 3, by simp [twT, mul_assoc]⟩
  · refine ⟨i + 5, 1, ?_⟩
    simp only [twT]
    simp only [Fin.isValue, Matrix.cons_val, Fin.reduceFinMk]
    rw [mul_assoc, tw_bba, ← mul_assoc, ← pow_add]
  · refine ⟨i + 4, 2, ?_⟩
    simp only [twT, Fin.isValue, Matrix.cons_val, Fin.reduceFinMk]
    rw [mul_assoc, tw_baa, ← mul_assoc, ← pow_add]

theorem twCover_mul_b (g : G) (hg : twCover g) : twCover (g * gb) := by
  obtain ⟨i, j, rfl⟩ := hg
  fin_cases j
  · exact ⟨i, 1, by simp [twT]⟩
  · exact ⟨i, 2, by simp [twT, mul_assoc]⟩
  · refine ⟨i + 3, 0, ?_⟩
    simp only [twT, Fin.isValue, Matrix.cons_val, Fin.reduceFinMk]
    rw [mul_assoc, tw_bbb, ← pow_add]; simp
  · refine ⟨i + 1, 3, ?_⟩
    simp only [twT, Fin.isValue, Matrix.cons_val, Fin.reduceFinMk]
    rw [mul_assoc, tw_bab, ← mul_assoc, pow_succ]

theorem twCover_pow_a (g : G) (hg : twCover g) (n : ℕ) : twCover (g * ga ^ n) := by
  induction n with
  | zero => simpa using hg
  | succ n ih => rw [pow_succ, ← mul_assoc]; exact twCover_mul_a _ ih

theorem twCover_pow_b (g : G) (hg : twCover g) (n : ℕ) : twCover (g * gb ^ n) := by
  induction n with
  | zero => simpa using hg
  | succ n ih => rw [pow_succ, ← mul_assoc]; exact twCover_mul_b _ ih

theorem twCover_all (g : G) : twCover g := by
  induction g using PresentedGroup.induction_on with
  | H z =>
    have key : ∀ x : FreeGroup (Fin 3), ∀ g : G, twCover g →
        twCover (g * PresentedGroup.mk relations x) := by
      intro x
      induction x using FreeGroup.induction_on with
      | C1 => intro g hg; simpa using hg
      | of i =>
        intro g hg
        fin_cases i
        · exact twCover_mul_a g hg
        · exact twCover_mul_b g hg
        · change twCover (g * gc)
          rw [tw_c_eq, ← mul_assoc]
          exact twCover_pow_a _ (twCover_pow_b g hg 5) 5
      | inv_of i _ =>
        intro g hg
        fin_cases i
        · change twCover (g * ga⁻¹)
          rw [tw_ainv]; exact twCover_pow_a g hg 5
        · change twCover (g * gb⁻¹)
          rw [tw_binv]; exact twCover_pow_b g hg 5
        · change twCover (g * gc⁻¹)
          rw [tw_cinv, ← mul_assoc]
          exact twCover_mul_b _ (twCover_mul_a g hg)
      | mul x y hx hy =>
        intro g hg
        rw [map_mul, ← mul_assoc]
        exact hy _ (hx g hg)
    simpa using key z 1 ⟨0, 0, by simp [twT]⟩

abbrev SL23 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

def twA : SL23 := ⟨!![0, 1; 2, 1], by decide⟩
def twB : SL23 := ⟨!![1, 1; 2, 0], by decide⟩
def twC : SL23 := ⟨!![2, 0; 2, 2], by decide⟩

def twImg : Fin 3 → SL23 := ![twA, twB, twC]

theorem twImg_rel : ∀ r ∈ relations, FreeGroup.lift twImg r = 1 := by
  rintro r (⟨i, j, rfl⟩ | rfl)
  · fin_cases i <;> fin_cases j <;> decide
  · decide

noncomputable def twHom : G →* SL23 := PresentedGroup.toGroup twImg_rel

theorem twHom_a : twHom ga = twA := PresentedGroup.toGroup.of twImg_rel
theorem twHom_b : twHom gb = twB := PresentedGroup.toGroup.of twImg_rel
theorem twHom_c : twHom gc = twC := PresentedGroup.toGroup.of twImg_rel

def twTimg : Fin 4 → SL23 := ![1, twB, twB * twB, twB * twA]

theorem twImg_inj : Function.Injective (fun p : Fin 6 × Fin 4 => twA ^ (p.1 : ℕ) * twTimg p.2) := by
  decide

noncomputable def twW (p : Fin 6 × Fin 4) : G := ga ^ (p.1 : ℕ) * twT p.2

theorem twHom_W (p : Fin 6 × Fin 4) : twHom (twW p) = twA ^ (p.1 : ℕ) * twTimg p.2 := by
  obtain ⟨i, j⟩ := p
  simp only [twW, map_mul, map_pow, twHom_a]
  congr 1
  fin_cases j <;> simp [twT, twTimg, twHom_a, twHom_b]

theorem twW_bij : Function.Bijective twW := by
  refine ⟨fun p q h => twImg_inj (by
    have := congrArg twHom h
    simpa only [twHom_W] using this), fun g => ?_⟩
  obtain ⟨i, j, rfl⟩ := twCover_all g
  exact ⟨(⟨i % 6, Nat.mod_lt _ (by norm_num)⟩, j), by simp [twW, tw_pow_mod]⟩

theorem twHom_inj : Function.Injective twHom := by
  intro g h hgh
  obtain ⟨p, rfl⟩ := twW_bij.2 g
  obtain ⟨q, rfl⟩ := twW_bij.2 h
  rw [twHom_W, twHom_W] at hgh
  rw [twImg_inj hgh]

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_492780.main := by
  refine ⟨?_, ?_⟩
  · rw [← Nat.card_eq_of_bijective twW twW_bij]
    simp
  · apply twHom_inj
    simp only [map_mul, map_one]
    change twHom gc * twHom gb * twHom gb * twHom gc * (twHom gc * twHom ga) = 1
    rw [twHom_a, twHom_b, twHom_c]
    decide
