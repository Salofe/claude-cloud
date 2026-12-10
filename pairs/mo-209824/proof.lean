import OMAStatements.S_mo_209824

/-!
Proof for mo-209824 (`α ≥ 2`). Take `F` the lattice triangle with vertices `(0,0), (1,0), (0,1)`.
It contains the open triangle `0 < x, 0 < y, x + y < 1`, so it is a convex lattice polygon with
positive area. Its area is at most `1/2`: `F` and its reflection `(1,1) - F` lie in the unit square
and meet only on the line `x + y = 1`, which is Lebesgue-null, and the reflection preserves volume.
A lattice parallelogram with vertex `v` and sides `a, b` is the image of the unit square under the
integer matrix with columns `a, b` followed by a translation, so its area is `|det|`, an integer.
If it contains `F` its area is positive, so it is at least `1`. Hence `1 ≤ α · area F ≤ α / 2`.
-/

namespace OMA.Helpers

open MeasureTheory Set OMA.S_mo_209824


abbrev E2 := Fin 2 → ℝ

noncomputable def tri : Set E2 :=
  convexHull ℝ (latticePt '' (({(0, 0), (1, 0), (0, 1)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)))

theorem tri_sub : tri ⊆ {p : E2 | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1} := by
  apply convexHull_min
  · rintro _ ⟨z, hz, rfl⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl <;> simp [latticePt]
  · intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem open_sub : {p : E2 | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1} ⊆ tri := by
  intro p hp
  obtain ⟨h0, h1, h2⟩ := hp
  have key : p = ∑ i : Fin 3, (![1 - p 0 - p 1, p 0, p 1] i) •
      (![latticePt (0, 0), latticePt (1, 0), latticePt (0, 1)] i) := by
    funext k
    fin_cases k <;> simp [Fin.sum_univ_three, latticePt]
  rw [key]
  apply (convex_convexHull ℝ _).sum_mem
  · intro i _; fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_three]; ring
  · intro i _
    apply subset_convexHull
    fin_cases i <;> exact mem_image_of_mem _ (by simp)

theorem open_isOpen : IsOpen {p : E2 | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1} := by
  apply IsOpen.inter (isOpen_lt continuous_const (continuous_apply 0))
  apply IsOpen.inter (isOpen_lt continuous_const (continuous_apply 1))
  exact isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const

theorem open_nonempty : ({p : E2 | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1}).Nonempty :=
  ⟨![1/4, 1/4], by simp; norm_num⟩

theorem tri_pos : 0 < volume tri :=
  (open_isOpen.measure_pos volume open_nonempty).trans_le (measure_mono open_sub)

theorem tri_fin : volume tri < ⊤ := by
  apply IsCompact.measure_lt_top
  apply Set.Finite.isCompact_convexHull
  exact (Finset.finite_toSet _).image _


/-- Reflection `p ↦ (1,1) - p`. -/
noncomputable def reflSet (X : Set E2) : Set E2 :=
  (fun x => (![1, 1] : E2) + x) '' ((-LinearMap.id : E2 →ₗ[ℝ] E2) '' X)

theorem vol_refl (X : Set E2) : volume (reflSet X) = volume X := by
  unfold reflSet
  rw [image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap]
  have : LinearMap.det (-LinearMap.id : E2 →ₗ[ℝ] E2) = 1 := by
    rw [← neg_one_smul ℝ (LinearMap.id : E2 →ₗ[ℝ] E2), LinearMap.det_smul, LinearMap.det_id,
      Module.finrank_fin_fun]; norm_num
  rw [this]; simp

theorem mem_refl {X : Set E2} {q : E2} (hq : q ∈ reflSet X) : ∃ p ∈ X, q = ![1, 1] - p := by
  obtain ⟨y, ⟨p, hp, rfl⟩, rfl⟩ := hq
  exact ⟨p, hp, by funext i; simp [sub_eq_add_neg]⟩

noncomputable def lineSet : AffineSubspace ℝ E2 :=
  AffineSubspace.mk' (![1, 0] : E2)
    (LinearMap.ker ((LinearMap.proj 0 : E2 →ₗ[ℝ] ℝ) + LinearMap.proj 1))

theorem lineSet_ne_top : lineSet ≠ ⊤ := by
  intro h
  have : (0 : E2) ∈ lineSet := h ▸ AffineSubspace.mem_top ℝ E2 0
  rw [lineSet, AffineSubspace.mem_mk'] at this
  simp at this

theorem inter_sub : tri ∩ reflSet tri ⊆ (lineSet : Set E2) := by
  rintro q ⟨h1, h2⟩
  obtain ⟨p, hp, rfl⟩ := mem_refl h2
  have a := tri_sub h1
  have b := tri_sub hp
  simp only [mem_ofPred_eq, Pi.sub_apply] at a b
  rw [SetLike.mem_coe, lineSet, AffineSubspace.mem_mk']
  simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.coe_proj, Function.eval,
    vsub_eq_sub, Pi.sub_apply]
  simp at a ⊢
  linarith

theorem union_sub : tri ∪ reflSet tri ⊆ Icc (0 : E2) 1 := by
  rintro q (h | h)
  · have a := tri_sub h
    simp only [mem_ofPred_eq] at a
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp <;> linarith
  · obtain ⟨p, hp, rfl⟩ := mem_refl h
    have a := tri_sub hp
    simp only [mem_ofPred_eq] at a
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp <;> linarith

theorem tri_meas : MeasurableSet tri := by
  apply IsClosed.measurableSet
  apply IsCompact.isClosed
  apply Set.Finite.isCompact_convexHull
  exact (Finset.finite_toSet _).image _

theorem refl_meas : MeasurableSet (reflSet tri) := by
  apply IsClosed.measurableSet
  apply IsCompact.isClosed
  unfold reflSet
  apply IsCompact.image _ (continuous_const.add continuous_id)
  apply IsCompact.image _ (LinearMap.continuous_of_finiteDimensional _)
  apply Set.Finite.isCompact_convexHull
  exact (Finset.finite_toSet _).image _

theorem tri_half : 2 * volume tri ≤ 1 := by
  have h := measure_union_add_inter (μ := volume) tri refl_meas
  rw [vol_refl, measure_mono_null inter_sub (Measure.addHaar_affineSubspace _ _ lineSet_ne_top),
    add_zero] at h
  have hsq : volume (Icc (0 : E2) 1) = 1 := by
    rw [Real.volume_Icc_pi]; simp
  calc 2 * volume tri = volume tri + volume tri := two_mul _
    _ = volume (tri ∪ reflSet tri) := h.symm
    _ ≤ volume (Icc (0 : E2) 1) := measure_mono union_sub
    _ = 1 := hsq

noncomputable def parMat (a b : ℤ × ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(a.1 : ℝ), (b.1 : ℝ); (a.2 : ℝ), (b.2 : ℝ)]

theorem par_eq (v a b : ℤ × ℤ) : latticeParallelogram v a b =
    (fun x => latticePt v + x) '' (Matrix.toLin' (parMat a b) '' Icc (0 : E2) 1) := by
  ext p
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    refine ⟨Matrix.toLin' (parMat a b) ![s, t], ⟨![s, t], ⟨fun i => ?_, fun i => ?_⟩, rfl⟩, ?_⟩
    · fin_cases i <;> simp [hs.1, ht.1]
    · fin_cases i <;> simp [hs.2, ht.2]
    · funext i
      fin_cases i <;> simp [parMat, latticePt, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x 0, ⟨hx.1 0, hx.2 0⟩, x 1, ⟨hx.1 1, hx.2 1⟩, ?_⟩
    funext i
    fin_cases i <;> simp [parMat, latticePt, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem vol_par (v a b : ℤ × ℤ) : volume (latticeParallelogram v a b) =
    ENNReal.ofReal |((a.1 * b.2 - b.1 * a.2 : ℤ) : ℝ)| := by
  rw [par_eq, image_add_left, measure_preimage_add, Measure.addHaar_image_linearMap,
    LinearMap.det_toLin', Real.volume_Icc_pi]
  simp [Matrix.det_fin_two, parMat]

end OMA.Helpers

open MeasureTheory Set OMA.Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_209824.main := by
  intro α hα
  have hpoly : OMA.S_mo_209824.IsConvexLatticePolygon tri :=
    ⟨{(0, 0), (1, 0), (0, 1)}, rfl,
      open_nonempty.mono (interior_maximal open_sub open_isOpen)⟩
  obtain ⟨v, a, b, hsub, harea⟩ := hα tri hpoly
  set d : ℤ := a.1 * b.2 - b.1 * a.2 with hd
  have hvP := vol_par v a b
  have hd0 : d ≠ 0 := by
    intro h0
    have : volume (OMA.S_mo_209824.latticeParallelogram v a b) = 0 := by
      rw [hvP, ← hd, h0]; simp
    exact (tri_pos.trans_le (measure_mono hsub)).ne' this
  have hP : (1 : ℝ) ≤ OMA.S_mo_209824.area (OMA.S_mo_209824.latticeParallelogram v a b) := by
    unfold OMA.S_mo_209824.area
    rw [hvP, ← hd, ENNReal.toReal_ofReal (abs_nonneg _)]
    have : (1 : ℤ) ≤ |d| := Int.one_le_abs hd0
    exact_mod_cast this
  have hT0 : 0 < OMA.S_mo_209824.area tri := ENNReal.toReal_pos tri_pos.ne' tri_fin.ne
  have hT1 : 2 * OMA.S_mo_209824.area tri ≤ 1 := by
    unfold OMA.S_mo_209824.area
    have h := ENNReal.toReal_mono ENNReal.one_ne_top tri_half
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_one] at h
  by_contra hlt
  push_neg at hlt
  nlinarith
