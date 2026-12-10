import OMAStatements.S_mo_428026
import Mathlib

/-! The Hankel matrix of derangement numbers is `L H Lᵀ`, where `H` is the Hankel matrix of
factorials and `L i k = (-1)^(i-k) C(i,k)` is lower unitriangular: both `d_m` and the entries of
`L H Lᵀ` equal the iterated forward difference `Δ^m (k ↦ k!)` at `0`. Hence the determinants
agree. -/

namespace OMA.Helpers.MO428026

open Finset fwdDiff

def fct (m : ℕ) : ℤ := (m.factorial : ℤ)

theorem iter_apply (m y : ℕ) :
    (Δ_[1])^[m] fct y = ∑ k ∈ range (m + 1), (-1 : ℤ) ^ (m - k) * (m.choose k) * fct (y + k) := by
  rw [fwdDiff_iter_eq_sum_shift]
  apply sum_congr rfl
  intro k _
  simp [smul_eq_mul, mul_assoc]

theorem term_eq (m k : ℕ) (hk : k ≤ m) :
    ((k + 1).ascFactorial (m - k) : ℤ) = (m.choose (m - k) : ℤ) * ((m - k).factorial : ℤ) := by
  have h1 := Nat.factorial_mul_ascFactorial k (m - k)
  have h2 := Nat.choose_mul_factorial_mul_factorial (n := m) (k := m - k) (by omega)
  have hkm : k + (m - k) = m := by omega
  have hmk : m - (m - k) = k := by omega
  rw [hkm] at h1
  rw [hmk] at h2
  have hpos : (0 : ℤ) < (k.factorial : ℤ) := by exact_mod_cast Nat.factorial_pos k
  have e : (k.factorial : ℤ) * ((k + 1).ascFactorial (m - k) : ℤ) =
      (k.factorial : ℤ) * ((m.choose (m - k) : ℤ) * ((m - k).factorial : ℤ)) := by
    have h1' : ((k.factorial * (k + 1).ascFactorial (m - k) : ℕ) : ℤ) = (m.factorial : ℤ) := by
      exact_mod_cast h1
    have h2' : ((m.choose (m - k) * (m - k).factorial * k.factorial : ℕ) : ℤ) = (m.factorial : ℤ) := by
      exact_mod_cast h2
    push_cast at h1' h2'
    linear_combination h1' - h2'
  exact mul_left_cancel₀ hpos.ne' e

theorem deriv_closed (m : ℕ) :
    (numDerangements m : ℤ) = (Δ_[1])^[m] fct 0 := by
  rw [numDerangements_sum, iter_apply]
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ m := by rw [mem_range] at hk; omega
  rw [show m + 1 - 1 - k = m - k by omega, term_eq m (m - k) (by omega),
    show m - (m - k) = k by omega]
  simp only [fct, zero_add]
  ring

theorem count_eq (m : ℕ) : (OMA.S_mo_428026.derangementCount m : ℤ) = (Δ_[1])^[m] fct 0 := by
  rw [← deriv_closed]
  unfold OMA.S_mo_428026.derangementCount
  rw [← card_derangements_fin_eq_numDerangements]
  congr 1
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun σ => Iff.rfl))

def L (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i k => (-1 : ℤ) ^ (i.val - k.val) * (i.val.choose k.val)

theorem L_det (n : ℕ) : (L n).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · apply Finset.prod_eq_one
    intro i _
    simp [L]
  · intro i j hij
    have hij' : i < j := hij
    simp [L, Nat.choose_eq_zero_of_lt (show i.val < j.val from hij')]

theorem fin_sum_to_range (n i : ℕ) (hi : i < n) (f : ℕ → ℤ) (hf : ∀ k, i < k → f k = 0) :
    ∑ k : Fin n, f k.val = ∑ k ∈ range (i + 1), f k := by
  rw [Fin.sum_univ_eq_sum_range (fun k => f k) n]
  symm
  apply Finset.sum_subset
  · intro k hk; simp only [mem_range] at hk ⊢; omega
  · intro k _ hk
    simp only [mem_range, not_lt] at hk
    exact hf k (by omega)

theorem entry (n : ℕ) (i j : Fin n) :
    (L n * (Matrix.of fun a b : Fin n => (Nat.factorial (a.val + b.val) : ℤ)) * (L n).transpose) i j =
      (Δ_[1])^[i.val + j.val] fct 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  have step1 : ∀ l : Fin n, ∑ k : Fin n, L n i k * (Nat.factorial (k.val + l.val) : ℤ) =
      (Δ_[1])^[i.val] fct l.val := by
    intro l
    calc ∑ k : Fin n, L n i k * (Nat.factorial (k.val + l.val) : ℤ)
        = ∑ k : Fin n, (fun k : ℕ => (-1 : ℤ) ^ (i.val - k) * (i.val.choose k) * fct (l.val + k))
            k.val := by
          apply sum_congr rfl
          intro k _
          simp [L, fct, add_comm]
      _ = ∑ k ∈ range (i.val + 1), (-1 : ℤ) ^ (i.val - k) * (i.val.choose k) * fct (l.val + k) :=
          fin_sum_to_range n i.val i.2
            (fun k : ℕ => (-1 : ℤ) ^ (i.val - k) * (i.val.choose k) * fct (l.val + k))
            (fun k hk => by simp [Nat.choose_eq_zero_of_lt hk])
      _ = _ := (iter_apply _ _).symm
  simp_rw [step1]
  have step2 : ∑ l : Fin n, (Δ_[1])^[i.val] fct l.val * L n j l =
      (Δ_[1])^[j.val] ((Δ_[1])^[i.val] fct) 0 := by
    calc ∑ l : Fin n, (Δ_[1])^[i.val] fct l.val * L n j l
        = ∑ l : Fin n, (fun l : ℕ => (Δ_[1])^[i.val] fct l * ((-1 : ℤ) ^ (j.val - l) *
            (j.val.choose l))) l.val := by
          apply sum_congr rfl
          intro l _
          simp [L]
      _ = ∑ l ∈ range (j.val + 1), (Δ_[1])^[i.val] fct l * ((-1 : ℤ) ^ (j.val - l) *
            (j.val.choose l)) :=
          fin_sum_to_range n j.val j.2
            (fun l : ℕ => (Δ_[1])^[i.val] fct l * ((-1 : ℤ) ^ (j.val - l) * (j.val.choose l)))
            (fun l hl => by simp [Nat.choose_eq_zero_of_lt hl])
      _ = _ := by
          rw [fwdDiff_iter_eq_sum_shift]
          apply sum_congr rfl
          intro l _
          simp [smul_eq_mul]
          ring
  rw [step2, ← Function.iterate_add_apply, add_comm]

end OMA.Helpers.MO428026

open OMA.Helpers.MO428026 in
theorem OMA.solution : type_of% @OMA.S_mo_428026.main := by
  intro n
  have key : (Matrix.of fun i j : Fin n => (OMA.S_mo_428026.derangementCount (i.val + j.val) : ℤ)) =
      L n * (Matrix.of fun a b : Fin n => (Nat.factorial (a.val + b.val) : ℤ)) * (L n).transpose := by
    ext i j
    rw [entry, Matrix.of_apply, count_eq]
  rw [key, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, L_det]
  ring
