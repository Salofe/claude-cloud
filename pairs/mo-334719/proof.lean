import OMAStatements.S_mo_334719
import Mathlib

namespace OMA.Helpers

open OMA.S_mo_334719

/-- Cast of an integer matrix to a real matrix. -/
abbrev m334c {n : ℕ} (M : Mat n ℤ) : Mat n ℝ := M.map (Int.castRingHom ℝ)

theorem m334_cast_mulVec {n : ℕ} (M : Mat n ℤ) (z : Fin n → ℤ) :
    (m334c M).mulVec (fun i => (z i : ℝ)) = fun i => ((M.mulVec z) i : ℝ) := by
  ext i
  have := (RingHom.map_mulVec (Int.castRingHom ℝ) M z i).symm
  simpa [Function.comp_def, m334c] using this

/-- If the columns of `B` lie in the lattice of `A`, then `B = A Z` for an integer matrix `Z`. -/
theorem m334_cols {n : ℕ} (A B : Mat n ℝ) (h : lattice B ⊆ lattice A) :
    ∃ Z : Mat n ℤ, B = A * m334c Z := by
  have hcol : ∀ j, ∃ z : Fin n → ℤ, A.mulVec (fun i => (z i : ℝ)) = fun i => B i j := by
    intro j
    have hm : (fun i => B i j) ∈ lattice B := by
      refine ⟨Pi.single j 1, ?_⟩
      ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    exact h hm
  choose Z hZ using hcol
  refine ⟨Matrix.of fun i j => Z j i, ?_⟩
  ext i j
  have := congrFun (hZ j) i
  simp only [Matrix.mulVec, dotProduct] at this
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, eq_intCast]
  exact this.symm

theorem m334_cancel {n : ℕ} (A : (Mat n ℝ)ˣ) (X : Mat n ℝ) (h : A.val = A.val * X) : X = 1 := by
  calc X = (A⁻¹).val * (A.val * X) := by rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = 1 := by rw [← h, Units.inv_mul]

theorem m334_int_one {n : ℕ} (M : Mat n ℤ) (h : m334c M = 1) : M = 1 := by
  ext i j
  have := congrFun (congrFun h i) j
  simp only [Matrix.map_apply, eq_intCast, Matrix.one_apply] at this
  rw [Matrix.one_apply]
  split_ifs at this ⊢ <;> exact_mod_cast this

end OMA.Helpers

open OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_334719.main := by
  intro n A B
  constructor
  · intro hL
    obtain ⟨Z, hZ⟩ := m334_cols A.val B.val (hL ▸ subset_rfl)
    obtain ⟨W, hW⟩ := m334_cols B.val A.val (hL ▸ subset_rfl)
    have h1 : Z * W = 1 := by
      apply m334_int_one
      apply m334_cancel A
      rw [show m334c (Z * W) = m334c Z * m334c W from Matrix.map_mul, ← mul_assoc, ← hZ, ← hW]
    have h2 : W * Z = 1 := by
      apply m334_int_one
      apply m334_cancel B
      rw [show m334c (W * Z) = m334c W * m334c Z from Matrix.map_mul, ← mul_assoc, ← hW, ← hZ]
    exact ⟨⟨Z, W, h1, h2⟩, hZ⟩
  · rintro ⟨U, hU⟩
    have hU' : B.val = A.val * m334c U.val := hU
    unfold OMA.S_mo_334719.lattice
    rw [hU']
    ext v
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨(U⁻¹).val.mulVec z, ?_⟩
      simp only
      rw [← Matrix.mulVec_mulVec, m334_cast_mulVec, Matrix.mulVec_mulVec, Units.mul_inv,
        Matrix.one_mulVec]
    · rintro ⟨z, rfl⟩
      refine ⟨U.val.mulVec z, ?_⟩
      simp only
      rw [← Matrix.mulVec_mulVec, m334_cast_mulVec]
