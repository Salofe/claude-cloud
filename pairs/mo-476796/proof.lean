import OMAStatements.S_mo_476796
import Mathlib

/-!
Proof idea. Write `a = K⁻¹`, `b = K⁻¹ E`, `c = F`, `d = F E + (27/64) K` (in the quantum group,
with `E, F, K, K⁻¹` the generators). From the defining relations, each of the four adjoint
operators maps each of `a, b, c, d` into their span (16 identities, proved for any `ℚ`-algebra
satisfying the relations by normal ordering). Hence `Cyclic ≤ span {a, b, c, d}`, which is finite
dimensional. If `K` were in this span, applying the two-dimensional representation
(`E, F` the elementary nilpotents, `K = diag (3, 1/3)`) and the trivial representation
(`K ↦ 1`, `E, F ↦ 0`) gives three linear equations in two unknown coefficients with no solution.
-/
namespace OMA.Helpers

section
variable {A : Type*} [Ring A] [Algebra ℚ A] (E F K Ki : A)

structure UqRel : Prop where
  kki : K * Ki = 1
  kik : Ki * K = 1
  ke : K * E = (9 : ℚ) • (E * K)
  kf : K * F = (1 / 9 : ℚ) • (F * K)
  ef : E * F - F * E = (3 / 8 : ℚ) • (K - Ki)

variable {E F K Ki}

theorem UqRel.r1 (h : UqRel E F K Ki) (x : A) : K * (Ki * x) = x := by
  rw [← mul_assoc, h.kki, one_mul]
theorem UqRel.r2 (h : UqRel E F K Ki) (x : A) : Ki * (K * x) = x := by
  rw [← mul_assoc, h.kik, one_mul]
theorem UqRel.r1' (h : UqRel E F K Ki) : K * Ki = 1 := h.kki
theorem UqRel.r2' (h : UqRel E F K Ki) : Ki * K = 1 := h.kik
theorem UqRel.ek (h : UqRel E F K Ki) : E * K = (1 / 9 : ℚ) • (K * E) := by
  rw [h.ke, smul_smul]; norm_num
theorem UqRel.r3 (h : UqRel E F K Ki) (x : A) : E * (K * x) = (1 / 9 : ℚ) • (K * (E * x)) := by
  rw [← mul_assoc, h.ek, smul_mul_assoc, mul_assoc]
theorem UqRel.eki (h : UqRel E F K Ki) : E * Ki = (9 : ℚ) • (Ki * E) := by
  calc E * Ki = Ki * (K * E * Ki) := by rw [mul_assoc, h.r2]
    _ = Ki * ((9 : ℚ) • (E * K) * Ki) := by rw [h.ke]
    _ = (9 : ℚ) • (Ki * E) := by
      rw [smul_mul_assoc, mul_smul_comm, mul_assoc E K Ki, h.kki, mul_one]
theorem UqRel.r4 (h : UqRel E F K Ki) (x : A) : E * (Ki * x) = (9 : ℚ) • (Ki * (E * x)) := by
  rw [← mul_assoc, h.eki, smul_mul_assoc, mul_assoc]
theorem UqRel.ef' (h : UqRel E F K Ki) : E * F = F * E + (3 / 8 : ℚ) • K - (3 / 8 : ℚ) • Ki := by
  have := h.ef
  rw [smul_sub] at this
  calc E * F = F * E + (E * F - F * E) := by abel
    _ = F * E + (3 / 8 : ℚ) • K - (3 / 8 : ℚ) • Ki := by rw [this]; abel
theorem UqRel.r5 (h : UqRel E F K Ki) (x : A) :
    E * (F * x) = F * (E * x) + (3 / 8 : ℚ) • (K * x) - (3 / 8 : ℚ) • (Ki * x) := by
  rw [← mul_assoc, h.ef', sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc]
theorem UqRel.r6' (h : UqRel E F K Ki) : K * F = (1 / 9 : ℚ) • (F * K) := h.kf
theorem UqRel.r6 (h : UqRel E F K Ki) (x : A) : K * (F * x) = (1 / 9 : ℚ) • (F * (K * x)) := by
  rw [← mul_assoc, h.kf, smul_mul_assoc, mul_assoc]
theorem UqRel.kif (h : UqRel E F K Ki) : Ki * F = (9 : ℚ) • (F * Ki) := by
  have h1 : F * Ki = (1 / 9 : ℚ) • (Ki * F) := by
    calc F * Ki = Ki * (K * F * Ki) := by rw [mul_assoc, h.r2]
      _ = Ki * ((1 / 9 : ℚ) • (F * K) * Ki) := by rw [h.kf]
      _ = (1 / 9 : ℚ) • (Ki * F) := by
        rw [smul_mul_assoc, mul_smul_comm, mul_assoc F K Ki, h.kki, mul_one]
  rw [h1, smul_smul]; norm_num
theorem UqRel.r7 (h : UqRel E F K Ki) (x : A) : Ki * (F * x) = (9 : ℚ) • (F * (Ki * x)) := by
  rw [← mul_assoc, h.kif, smul_mul_assoc, mul_assoc]

theorem UqRel.ids (h : UqRel E F K Ki) :
    let d := F * E + (27 / 64 : ℚ) • K
    -- adj E
    (E * Ki - K * Ki * Ki * E = (8 : ℚ) • (Ki * E)) ∧
    (E * (Ki * E) - K * (Ki * E) * Ki * E = 0) ∧
    (E * F - K * F * Ki * E = (-3 / 8 : ℚ) • Ki + (8 / 9 : ℚ) • d) ∧
    (E * d - K * d * Ki * E = (-3 / 8 : ℚ) • (Ki * E)) ∧
    -- adj F
    ((F * Ki - Ki * F) * K = (-8 : ℚ) • F) ∧
    ((F * (Ki * E) - Ki * E * F) * K = (3 / 8 : ℚ) • Ki + (-8 / 9 : ℚ) • d) ∧
    ((F * F - F * F) * K = 0) ∧
    ((F * d - d * F) * K = (3 / 8 : ℚ) • F) ∧
    -- adj K
    (K * Ki * Ki = Ki) ∧ (K * (Ki * E) * Ki = (9 : ℚ) • (Ki * E)) ∧
    (K * F * Ki = (1 / 9 : ℚ) • F) ∧ (K * d * Ki = d) ∧
    -- adj Ki
    (Ki * Ki * K = Ki) ∧ (Ki * (Ki * E) * K = (1 / 9 : ℚ) • (Ki * E)) ∧
    (Ki * F * K = (9 : ℚ) • F) ∧ (Ki * d * K = d) := by
  intro d
  have hm : ∀ x : A, x * 1 = x := mul_one
  simp only [d, mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    h.r1, h.r2, h.r3, h.r4, h.r5, h.r6, h.r7, h.r1', h.r2', h.ek, h.eki, h.ef', h.kf, h.kif,
    smul_add, smul_sub, smul_smul, mul_one, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | module

end

open OMA.S_mo_476796

theorem uq_gen_rel : UqRel (gen .e) (gen .f) (gen .k) (gen .kinv) := by
  have r : ∀ {x y : Free}, Relations x y →
      RingQuot.mkAlgHom ℚ Relations x = RingQuot.mkAlgHom ℚ Relations y :=
    fun h => RingQuot.mkAlgHom_rel ℚ h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := r Relations.k_kinv
    simpa [map_mul, gen] using this
  · have := r Relations.kinv_k
    simpa [map_mul, gen] using this
  · have := r Relations.k_e
    rw [map_mul, map_nsmul, map_mul] at this
    rw [show ((9 : ℚ) • (gen .e * gen .k)) = (9 : ℕ) • (gen .e * gen .k) by
      rw [← Nat.cast_smul_eq_nsmul ℚ]; norm_num]
    exact this
  · have := r Relations.k_f
    rw [map_mul, map_smul, map_mul] at this
    exact this
  · have := r Relations.e_f
    rw [map_sub, map_mul, map_mul, map_smul, map_sub] at this
    exact this

def uqMat : Generator → Matrix (Fin 2) (Fin 2) ℚ
  | .e => !![0, 1; 0, 0]
  | .f => !![0, 0; 1, 0]
  | .k => !![3, 0; 0, 1 / 3]
  | .kinv => !![1 / 3, 0; 0, 3]

def uqTriv : Generator → ℚ
  | .e => 0
  | .f => 0
  | .k => 1
  | .kinv => 1

noncomputable def uqRho : QuantumGroup →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ uqMat, fun x y h => by
    cases h <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [freeGen, uqMat, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat, Matrix.ofNat_apply] <;> norm_num)⟩

noncomputable def uqRho0 : QuantumGroup →ₐ[ℚ] ℚ :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ uqTriv, fun x y h => by
    cases h <;> simp [freeGen, uqTriv]⟩

theorem uqRho_gen (g : Generator) : uqRho (gen g) = uqMat g := by
  simp [uqRho, gen, freeGen]

theorem uqRho0_gen (g : Generator) : uqRho0 (gen g) = uqTriv g := by
  simp [uqRho0, gen, freeGen]

noncomputable def uqVec : Fin 4 → QuantumGroup :=
  ![gen .kinv, gen .kinv * gen .e, gen .f, gen .f * gen .e + (27 / 64 : ℚ) • gen .k]

noncomputable def uqW : Submodule ℚ QuantumGroup := Submodule.span ℚ (Set.range uqVec)

theorem uqW_mem (i : Fin 4) : uqVec i ∈ uqW := Submodule.subset_span ⟨i, rfl⟩

theorem uqW_closed (g : Generator) (x : QuantumGroup) (hx : x ∈ uqW) : adj g x ∈ uqW := by
  have hid := uq_gen_rel.ids
  simp only at hid
  obtain ⟨e1, e2, e3, e4, f1, f2, f3, f4, k1, k2, k3, k4, i1, i2, i3, i4⟩ := hid
  have m0 := uqW_mem 0
  have m1 := uqW_mem 1
  have m2 := uqW_mem 2
  have m3 := uqW_mem 3
  simp only [uqVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at m0 m1 m2 m3
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    fin_cases i <;> cases g <;>
      simp only [uqVec, adj, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, Fin.isValue] <;>
      first
      | (rw [e1]; exact uqW.smul_mem _ m1)
      | (rw [e2]; exact uqW.zero_mem)
      | (rw [e3]; exact uqW.add_mem (uqW.smul_mem _ m0) (uqW.smul_mem _ m3))
      | (rw [e4]; exact uqW.smul_mem _ m1)
      | (rw [f1]; exact uqW.smul_mem _ m2)
      | (rw [f2]; exact uqW.add_mem (uqW.smul_mem _ m0) (uqW.smul_mem _ m3))
      | (rw [f3]; exact uqW.zero_mem)
      | (rw [f4]; exact uqW.smul_mem _ m2)
      | (rw [k1]; exact m0)
      | (rw [k2]; exact uqW.smul_mem _ m1)
      | (rw [k3]; exact uqW.smul_mem _ m2)
      | (rw [k4]; exact m3)
      | (rw [i1]; exact m0)
      | (rw [i2]; exact uqW.smul_mem _ m1)
      | (rw [i3]; exact uqW.smul_mem _ m2)
      | (rw [i4]; exact m3)
  | zero => cases g <;> simp [adj]
  | add y z _ _ hy hz =>
    have e : adj g (y + z) = adj g y + adj g z := by
      cases g <;> simp only [adj, mul_add, add_mul, mul_sub, sub_mul] <;> abel
    rw [e]; exact uqW.add_mem hy hz
  | smul r y _ hy =>
    have e : adj g (r • y) = r • adj g y := by
      cases g <;> simp only [adj, mul_smul_comm, smul_mul_assoc, sub_mul, smul_sub, mul_sub]
    rw [e]; exact uqW.smul_mem r hy

theorem uq_cyclic_le : Cyclic ≤ uqW :=
  sInf_le ⟨by simpa [uqVec] using uqW_mem 0, fun g x hx => uqW_closed g x hx⟩

theorem uq_k_not_mem : gen .k ∉ uqW := by
  intro hk
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hk
  rw [Fin.sum_univ_four] at hc
  have h2 := congrArg uqRho hc
  have h0 := congrArg uqRho0 hc
  simp only [map_add, map_smul, map_mul, uqVec, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    uqRho_gen, uqRho0_gen, uqMat, uqTriv] at h2 h0
  have h00 := congrFun (congrFun h2 0) 0
  have h11 := congrFun (congrFun h2 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h11 h0
  linarith

end OMA.Helpers

open OMA.Helpers OMA.S_mo_476796 in
theorem OMA.solution : type_of% @OMA.S_mo_476796.main := by
  refine ⟨?_, fun h => uq_k_not_mem (uq_cyclic_le h)⟩
  haveI : FiniteDimensional ℚ uqW :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range uqVec)
  exact Submodule.finiteDimensional_of_le uq_cyclic_le
